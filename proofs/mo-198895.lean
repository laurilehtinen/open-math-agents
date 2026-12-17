import OMAStatements.S_mo_198895
import Mathlib

namespace MO198895

open OMA.S_mo_198895 Filter
open scoped Asymptotics BigOperators

/-- Structured RAM program AST compiling cleanly to `List Instruction` without manual PCs. -/
inductive Prog where
  | empty : Prog
  | instr : Instruction → Prog
  | seq : Prog → Prog → Prog
  | ifNatLE : ℕ → ℕ → Prog → Prog → Prog
  | ifRealLE : ℕ → ℕ → Prog → Prog → Prog
  | whileNatLT : ℕ → ℕ → Prog → Prog
  | accept : Prog
  | reject : Prog

/-- Compiled length of a structured program. -/
def Prog.len : Prog → ℕ
  | .empty => 0
  | .instr _ => 1
  | .seq p₁ p₂ => p₁.len + p₂.len
  | .ifNatLE _ _ p₁ p₂ => 2 + p₁.len + p₂.len
  | .ifRealLE _ _ p₁ p₂ => 2 + p₁.len + p₂.len
  | .whileNatLT _ _ body => 2 + body.len
  | .accept => 1
  | .reject => 1

/-- Compile a structured program starting at program counter `off`. -/
def Prog.compile : Prog → ℕ → List Instruction
  | .empty, _ => []
  | .instr i, _ => [i]
  | .seq p₁ p₂, off => p₁.compile off ++ p₂.compile (off + p₁.len)
  | .ifNatLE a b p₁ p₂, off =>
      [.ifNatLE a b (off + 1) (off + 2 + p₁.len)] ++
      p₁.compile (off + 1) ++
      [.jump (off + 2 + p₁.len + p₂.len)] ++
      p₂.compile (off + 2 + p₁.len)
  | .ifRealLE a b p₁ p₂, off =>
      [.ifRealLE a b (off + 1) (off + 2 + p₁.len)] ++
      p₁.compile (off + 1) ++
      [.jump (off + 2 + p₁.len + p₂.len)] ++
      p₂.compile (off + 2 + p₁.len)
  | .whileNatLT a b body, off =>
      [.ifNatLE b a (off + 2 + body.len) (off + 1)] ++
      body.compile (off + 1) ++
      [.jump off]
  | .accept, _ => [.accept]
  | .reject, _ => [.reject]

lemma Prog.compile_length (p : Prog) (off : ℕ) : (p.compile off).length = p.len := by
  induction p generalizing off with
  | empty => rfl
  | instr _ => rfl
  | seq p₁ p₂ ih₁ ih₂ => simp [Prog.compile, Prog.len, ih₁, ih₂]
  | ifNatLE a b p₁ p₂ ih₁ ih₂ => simp [Prog.compile, Prog.len, ih₁, ih₂]; omega
  | ifRealLE a b p₁ p₂ ih₁ ih₂ => simp [Prog.compile, Prog.len, ih₁, ih₂]; omega
  | whileNatLT a b body ih => simp [Prog.compile, Prog.len, ih]; omega
  | accept => rfl
  | reject => rfl

/-- Straight-line basic block built from a list of instructions. -/
def Prog.block : List Instruction → Prog
  | [] => .empty
  | i :: is => .seq (.instr i) (Prog.block is)

lemma Prog.block_len (is : List Instruction) : (Prog.block is).len = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [Prog.block, Prog.len, ih]; omega

/-- Derived control-flow combinators. -/
def Prog.ifNatLT (a b : ℕ) (pThen pElse : Prog) : Prog :=
  .ifNatLE b a pElse pThen

def Prog.ifNatEq (a b : ℕ) (pThen pElse : Prog) : Prog :=
  .ifNatLE a b (.ifNatLE b a pThen pElse) pElse

def Prog.ifRealLT (a b : ℕ) (pThen pElse : Prog) : Prog :=
  .ifRealLE b a pElse pThen

/-- `Embeds big off p` means `big` contains `p.compile off` verbatim starting at index `off`. -/
def Embeds (big : List Instruction) (off : ℕ) (p : Prog) : Prop :=
  ∀ j < p.len, big[off + j]? = (p.compile off)[j]?

lemma embeds_compile (p : Prog) : Embeds (p.compile 0) 0 p := by
  intro j _
  simp

lemma embeds_instr {big : List Instruction} {off : ℕ} {i : Instruction}
    (h : Embeds big off (.instr i)) : big[off]? = some i := by
  simpa [Prog.compile, Prog.len] using h 0 (by simp [Prog.len])

lemma embeds_accept {big : List Instruction} {off : ℕ}
    (h : Embeds big off .accept) : big[off]? = some .accept := by
  simpa [Prog.compile, Prog.len] using h 0 (by simp [Prog.len])

lemma embeds_reject {big : List Instruction} {off : ℕ}
    (h : Embeds big off .reject) : big[off]? = some .reject := by
  simpa [Prog.compile, Prog.len] using h 0 (by simp [Prog.len])

lemma embeds_seq_left {big : List Instruction} {off : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.seq p₁ p₂)) : Embeds big off p₁ := by
  intro j hj
  have h1 := h j (by simp [Prog.len]; omega)
  have hlen : (p₁.compile off).length = p₁.len := p₁.compile_length off
  simp only [Prog.compile] at h1
  rw [List.getElem?_append_left (by omega)] at h1
  exact h1

lemma embeds_seq_right {big : List Instruction} {off : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.seq p₁ p₂)) : Embeds big (off + p₁.len) p₂ := by
  intro j hj
  have h1 := h (p₁.len + j) (by simp [Prog.len]; omega)
  have hlen : (p₁.compile off).length = p₁.len := p₁.compile_length off
  simp only [Prog.compile] at h1
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left] at h1
  simpa [Nat.add_assoc] using h1

lemma embeds_ifNatLE_head {big : List Instruction} {off a b : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.ifNatLE a b p₁ p₂)) :
    big[off]? = some (.ifNatLE a b (off + 1) (off + 2 + p₁.len)) := by
  have h1 := h 0 (by simp [Prog.len])
  simpa [Prog.compile] using h1

lemma embeds_ifNatLE_then {big : List Instruction} {off a b : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.ifNatLE a b p₁ p₂)) : Embeds big (off + 1) p₁ := by
  intro j hj
  have h1 := h (j + 1) (by simp [Prog.len]; omega)
  have hlen1 := p₁.compile_length (off + 1)
  simp only [Prog.compile, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_left (by omega)] at h1
  have hidx : off + 1 + j = off + (j + 1) := by omega
  rw [hidx]
  exact h1

lemma embeds_ifNatLE_jump {big : List Instruction} {off a b : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.ifNatLE a b p₁ p₂)) :
    big[off + 1 + p₁.len]? = some (.jump (off + 2 + p₁.len + p₂.len)) := by
  have h1 := h (p₁.len + 1) (by simp [Prog.len]; omega)
  have hlen1 := p₁.compile_length (off + 1)
  simp only [Prog.compile, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self] at h1
  have hidx : off + 1 + p₁.len = off + (p₁.len + 1) := by omega
  rw [hidx]
  simpa using h1

lemma embeds_ifNatLE_else {big : List Instruction} {off a b : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.ifNatLE a b p₁ p₂)) : Embeds big (off + 2 + p₁.len) p₂ := by
  intro j hj
  have h1 := h (p₁.len + j + 2) (by simp [Prog.len]; omega)
  have hlen1 := p₁.compile_length (off + 1)
  simp only [Prog.compile, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_right (by omega), hlen1] at h1
  have h3 : p₁.len + j + 1 - p₁.len = j + 1 := by omega
  rw [h3, List.getElem?_cons_succ] at h1
  have hidx : off + 2 + p₁.len + j = off + (p₁.len + j + 2) := by omega
  rw [hidx]
  exact h1

lemma embeds_ifRealLE_head {big : List Instruction} {off a b : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.ifRealLE a b p₁ p₂)) :
    big[off]? = some (.ifRealLE a b (off + 1) (off + 2 + p₁.len)) := by
  have h1 := h 0 (by simp [Prog.len])
  simpa [Prog.compile] using h1

lemma embeds_ifRealLE_then {big : List Instruction} {off a b : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.ifRealLE a b p₁ p₂)) : Embeds big (off + 1) p₁ := by
  intro j hj
  have h1 := h (j + 1) (by simp [Prog.len]; omega)
  have hlen1 := p₁.compile_length (off + 1)
  simp only [Prog.compile, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_left (by omega)] at h1
  have hidx : off + 1 + j = off + (j + 1) := by omega
  rw [hidx]
  exact h1

lemma embeds_ifRealLE_jump {big : List Instruction} {off a b : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.ifRealLE a b p₁ p₂)) :
    big[off + 1 + p₁.len]? = some (.jump (off + 2 + p₁.len + p₂.len)) := by
  have h1 := h (p₁.len + 1) (by simp [Prog.len]; omega)
  have hlen1 := p₁.compile_length (off + 1)
  simp only [Prog.compile, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self] at h1
  have hidx : off + 1 + p₁.len = off + (p₁.len + 1) := by omega
  rw [hidx]
  simpa using h1

lemma embeds_ifRealLE_else {big : List Instruction} {off a b : ℕ} {p₁ p₂ : Prog}
    (h : Embeds big off (.ifRealLE a b p₁ p₂)) : Embeds big (off + 2 + p₁.len) p₂ := by
  intro j hj
  have h1 := h (p₁.len + j + 2) (by simp [Prog.len]; omega)
  have hlen1 := p₁.compile_length (off + 1)
  simp only [Prog.compile, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_right (by omega), hlen1] at h1
  have h3 : p₁.len + j + 1 - p₁.len = j + 1 := by omega
  rw [h3, List.getElem?_cons_succ] at h1
  have hidx : off + 2 + p₁.len + j = off + (p₁.len + j + 2) := by omega
  rw [hidx]
  exact h1

lemma embeds_whileNatLT_head {big : List Instruction} {off a b : ℕ} {body : Prog}
    (h : Embeds big off (.whileNatLT a b body)) :
    big[off]? = some (.ifNatLE b a (off + 2 + body.len) (off + 1)) := by
  have h1 := h 0 (by simp [Prog.len])
  simpa [Prog.compile] using h1

lemma embeds_whileNatLT_body {big : List Instruction} {off a b : ℕ} {body : Prog}
    (h : Embeds big off (.whileNatLT a b body)) : Embeds big (off + 1) body := by
  intro j hj
  have h1 := h (j + 1) (by simp [Prog.len]; omega)
  have hlen := body.compile_length (off + 1)
  simp only [Prog.compile, List.cons_append, List.nil_append, List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_left (by omega)] at h1
  have hidx : off + 1 + j = off + (j + 1) := by omega
  rw [hidx]
  exact h1

lemma embeds_whileNatLT_back {big : List Instruction} {off a b : ℕ} {body : Prog}
    (h : Embeds big off (.whileNatLT a b body)) :
    big[off + 1 + body.len]? = some (.jump off) := by
  have h1 := h (body.len + 1) (by simp [Prog.len]; omega)
  have hlen := body.compile_length (off + 1)
  simp only [Prog.compile, List.cons_append, List.nil_append, List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self] at h1
  have hidx : off + 1 + body.len = off + (body.len + 1) := by omega
  rw [hidx]
  simpa using h1

/-- PC-independent memory snapshot of a RAM `State`. -/
structure Mem where
  natReg : ℕ → ℕ
  realReg : ℕ → ℝ
  result : ℕ → ℕ

def memOf (s : State) : Mem := ⟨s.natReg, s.realReg, s.result⟩

def Mem.putNat (m : Mem) (dst val : ℕ) : Mem :=
  { m with natReg := Function.update m.natReg dst val }

def Mem.putReal (m : Mem) (dst : ℕ) (val : ℝ) : Mem :=
  { m with realReg := Function.update m.realReg dst val }

def Mem.putResult (m : Mem) (slot val : ℕ) : Mem :=
  { m with result := Function.update m.result slot val }

lemma memOf_with_pc (s : State) (j : ℕ) : memOf { s with pc := j } = memOf s := rfl

lemma iterate_add_apply' {α : Type*} (f : α → α) (t₁ t₂ : ℕ) (x : α) :
    f^[t₁ + t₂] x = f^[t₂] (f^[t₁] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- Straight-line (non-branching, non-halting) instructions. -/
def isSimple : Instruction → Bool
  | .jump _ => false
  | .ifNatLE _ _ _ _ => false
  | .ifRealLE _ _ _ _ => false
  | .accept => false
  | .reject => false
  | _ => true

/-- Pure memory effect of a simple instruction. -/
noncomputable def instrMem (k : ℕ) (v : ℕ → Vector) (target : Vector)
    (i : Instruction) (m : Mem) : Mem :=
  match i with
  | .natConst d a => m.putNat d a
  | .natAdd d a b => m.putNat d (m.natReg a + m.natReg b)
  | .natSub d a b => m.putNat d (m.natReg a - m.natReg b)
  | .natLoad d a => m.putNat d (m.natReg (m.natReg a))
  | .natStore a b => m.putNat (m.natReg a) (m.natReg b)
  | .realAdd d a b => m.putReal d (m.realReg a + m.realReg b)
  | .realSub d a b => m.putReal d (m.realReg a - m.realReg b)
  | .realLoad d a => m.putReal d (m.realReg (m.natReg a))
  | .realStore a b => m.putReal (m.natReg a) (m.realReg b)
  | .readPoint d idx c => m.putReal d (if m.natReg idx < k then v (m.natReg idx) c else 0)
  | .readTarget d c => m.putReal d (target c)
  | .output a b => m.putResult (m.natReg a) (m.natReg b)
  | _ => m

/-- Pure memory effect of a list of simple instructions. -/
noncomputable def execBlock (k : ℕ) (v : ℕ → Vector) (target : Vector) :
    List Instruction → Mem → Mem
  | [], m => m
  | i :: is, m => execBlock k v target is (instrMem k v target i m)

lemma step_simple {big : List Instruction} {k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {i : Instruction} (hsimple : isSimple i = true) (hi : big[s.pc]? = some i) :
    (step big k v target s).pc = s.pc + 1 ∧
    memOf (step big k v target s) = instrMem k v target i (memOf s) := by
  cases i with
  | natConst d a => simp [step, hi, State.putNat, memOf, instrMem, Mem.putNat]
  | natAdd d a b => simp [step, hi, State.putNat, memOf, instrMem, Mem.putNat]
  | natSub d a b => simp [step, hi, State.putNat, memOf, instrMem, Mem.putNat]
  | natLoad d a => simp [step, hi, State.putNat, memOf, instrMem, Mem.putNat]
  | natStore a b => simp [step, hi, State.putNat, memOf, instrMem, Mem.putNat]
  | realAdd d a b => simp [step, hi, State.putReal, memOf, instrMem, Mem.putReal]
  | realSub d a b => simp [step, hi, State.putReal, memOf, instrMem, Mem.putReal]
  | realLoad d a => simp [step, hi, State.putReal, memOf, instrMem, Mem.putReal]
  | realStore a b => simp [step, hi, State.putReal, memOf, instrMem, Mem.putReal]
  | readPoint d idx c => simp [step, hi, State.putReal, memOf, instrMem, Mem.putReal]; rfl
  | readTarget d c => simp [step, hi, State.putReal, memOf, instrMem, Mem.putReal]
  | output a b => simp [step, hi, memOf, instrMem, Mem.putResult]
  | jump _ => simp [isSimple] at hsimple
  | ifNatLE _ _ _ _ => simp [isSimple] at hsimple
  | ifRealLE _ _ _ _ => simp [isSimple] at hsimple
  | accept => simp [isSimple] at hsimple
  | reject => simp [isSimple] at hsimple

/-- Bounded normal-exit OR early-halt specification for a block of length `len` at `off`. -/
def Exec (big : List Instruction) (off len : ℕ) (k : ℕ) (v : ℕ → Vector) (target : Vector)
    (s : State) (Q : Mem → Prop) (H : State → Prop) (bound : ℕ) : Prop :=
  ∃ t ≤ bound,
    let s' := (step big k v target)^[t] s
    (s'.pc = off + len ∧ Q (memOf s')) ∨ H s'

/-- Unbounded execution specification (used for the `n ≠ 5` general branch). -/
def ExecU (big : List Instruction) (off len : ℕ) (k : ℕ) (v : ℕ → Vector) (target : Vector)
    (s : State) (Q : Mem → Prop) (H : State → Prop) : Prop :=
  ∃ bound, Exec big off len k v target s Q H bound

lemma exec_mono {big : List Instruction} {off len k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {Q₁ Q₂ : Mem → Prop} {H₁ H₂ : State → Prop} {b₁ b₂ : ℕ}
    (h : Exec big off len k v target s Q₁ H₁ b₁)
    (hb : b₁ ≤ b₂) (hQ : ∀ m, Q₁ m → Q₂ m) (hH : ∀ s', H₁ s' → H₂ s') :
    Exec big off len k v target s Q₂ H₂ b₂ := by
  rcases h with ⟨t, ht, hres⟩
  refine ⟨t, ht.trans hb, ?_⟩
  rcases hres with ⟨hpc, hq⟩ | hh
  · exact Or.inl ⟨hpc, hQ _ hq⟩
  · exact Or.inr (hH _ hh)

lemma execU_of_exec {big : List Instruction} {off len k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {Q : Mem → Prop} {H : State → Prop} {b : ℕ}
    (h : Exec big off len k v target s Q H b) :
    ExecU big off len k v target s Q H :=
  ⟨b, h⟩

lemma execU_mono {big : List Instruction} {off len k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {Q₁ Q₂ : Mem → Prop} {H₁ H₂ : State → Prop}
    (h : ExecU big off len k v target s Q₁ H₁)
    (hQ : ∀ m, Q₁ m → Q₂ m) (hH : ∀ s', H₁ s' → H₂ s') :
    ExecU big off len k v target s Q₂ H₂ := by
  rcases h with ⟨b, hb⟩
  exact ⟨b, exec_mono hb le_rfl hQ hH⟩

lemma exec_empty {big : List Instruction} {off k : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {Q : Mem → Prop} {H : State → Prop}
    (hpc : s.pc = off) (hQ : Q (memOf s)) :
    Exec big off 0 k v target s Q H 0 :=
  ⟨0, le_rfl, Or.inl ⟨by simpa using hpc, hQ⟩⟩

lemma exec_accept {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {Q : Mem → Prop} (hemb : Embeds big off .accept) (hpc : s.pc = off)
    (hValid : Valid k n v target (fun i => (memOf s).result i.val)) :
    Exec big off 1 k v target s Q (CorrectAnswer big k n v target) 0 := by
  refine ⟨0, le_rfl, Or.inr ?_⟩
  dsimp [CorrectAnswer]
  rw [hpc, embeds_accept hemb]
  exact hValid

lemma exec_reject {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector} {target : Vector}
    {s : State} {Q : Mem → Prop} (hemb : Embeds big off .reject) (hpc : s.pc = off)
    (hNo : ¬ ∃ f, Valid k n v target f) :
    Exec big off 1 k v target s Q (CorrectAnswer big k n v target) 0 := by
  refine ⟨0, le_rfl, Or.inr ?_⟩
  dsimp [CorrectAnswer]
  rw [hpc, embeds_reject hemb]
  exact hNo

lemma exec_instr_simple {big : List Instruction} {off k : ℕ} {v : ℕ → Vector} {target : Vector}
    {i : Instruction} {s : State} {Q : Mem → Prop} {H : State → Prop}
    (hsimple : isSimple i = true) (hemb : Embeds big off (.instr i))
    (hpc : s.pc = off) (hQ : Q (instrMem k v target i (memOf s))) :
    Exec big off 1 k v target s Q H 1 := by
  have hi : big[s.pc]? = some i := by rw [hpc]; exact embeds_instr hemb
  have hs := step_simple (k := k) (v := v) (target := target) hsimple hi
  refine ⟨1, le_rfl, Or.inl ?_⟩
  simp only [Function.iterate_one]
  exact ⟨by rw [hs.1, hpc], by rw [hs.2]; exact hQ⟩

lemma exec_seq {big : List Instruction} {off k : ℕ} {v : ℕ → Vector} {target : Vector}
    {p₁ p₂ : Prog} {s : State} {Q₁ Q₂ : Mem → Prop} {H : State → Prop} {b₁ b₂ : ℕ}
    (h₁ : Exec big off p₁.len k v target s Q₁ H b₁)
    (h₂ : ∀ s₁, s₁.pc = off + p₁.len → Q₁ (memOf s₁) →
      Exec big (off + p₁.len) p₂.len k v target s₁ Q₂ H b₂) :
    Exec big off (p₁.len + p₂.len) k v target s Q₂ H (b₁ + b₂) := by
  rcases h₁ with ⟨t₁, ht₁, hres₁⟩
  rcases hres₁ with ⟨hpc₁, hq₁⟩ | hh₁
  · rcases h₂ _ hpc₁ hq₁ with ⟨t₂, ht₂, hres₂⟩
    refine ⟨t₁ + t₂, by omega, ?_⟩
    rw [iterate_add_apply']
    rcases hres₂ with ⟨hpc₂, hq₂⟩ | hh₂
    · exact Or.inl ⟨by omega, hq₂⟩
    · exact Or.inr hh₂
  · exact ⟨t₁, by omega, Or.inr hh₁⟩

lemma execU_seq {big : List Instruction} {off k : ℕ} {v : ℕ → Vector} {target : Vector}
    {p₁ p₂ : Prog} {s : State} {Q₁ Q₂ : Mem → Prop} {H : State → Prop}
    (h₁ : ExecU big off p₁.len k v target s Q₁ H)
    (h₂ : ∀ s₁, s₁.pc = off + p₁.len → Q₁ (memOf s₁) →
      ExecU big (off + p₁.len) p₂.len k v target s₁ Q₂ H) :
    ExecU big off (p₁.len + p₂.len) k v target s Q₂ H := by
  rcases h₁ with ⟨b₁, t₁, ht₁, hres₁⟩
  rcases hres₁ with ⟨hpc₁, hq₁⟩ | hh₁
  · rcases h₂ _ hpc₁ hq₁ with ⟨b₂, t₂, ht₂, hres₂⟩
    refine ⟨b₁ + b₂, t₁ + t₂, by omega, ?_⟩
    rw [iterate_add_apply']
    rcases hres₂ with ⟨hpc₂, hq₂⟩ | hh₂
    · exact Or.inl ⟨by omega, hq₂⟩
    · exact Or.inr hh₂
  · exact ⟨b₁, t₁, ht₁, Or.inr hh₁⟩

lemma exec_block {big : List Instruction} {off k : ℕ} {v : ℕ → Vector} {target : Vector}
    {is : List Instruction} {s : State} {Q : Mem → Prop} {H : State → Prop}
    (hsimple : is.all isSimple = true)
    (hemb : Embeds big off (Prog.block is))
    (hpc : s.pc = off)
    (hQ : Q (execBlock k v target is (memOf s))) :
    Exec big off (Prog.block is).len k v target s Q H is.length := by
  induction is generalizing off s with
  | nil =>
    exact exec_empty hpc hQ
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hsimple
    have hemb_i : Embeds big off (.instr i) := embeds_seq_left hemb
    have hemb_is : Embeds big (off + 1) (Prog.block is) := embeds_seq_right hemb
    have h1 : Exec big off 1 k v target s (fun m => m = instrMem k v target i (memOf s)) H 1 :=
      exec_instr_simple hsimple.1 hemb_i hpc rfl
    have h2 : Exec big off (1 + (Prog.block is).len) k v target s Q H (1 + is.length) :=
      exec_seq (p₁ := .instr i) (p₂ := Prog.block is)
        (Q₁ := fun m => m = instrMem k v target i (memOf s)) h1
        fun s₁ hpc₁ hm₁ => ih hsimple.2 hemb_is hpc₁ (by rw [hm₁]; exact hQ)
    have hlen_eq : (Prog.block (i :: is)).len = 1 + (Prog.block is).len := rfl
    have hlist_eq : (i :: is).length = 1 + is.length := by simp; omega
    rw [hlen_eq, hlist_eq]
    exact h2

lemma exec_ifNatLE {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {p₁ p₂ : Prog} {s : State} {Q : Mem → Prop} {H : State → Prop} {b₁ b₂ : ℕ}
    (hemb : Embeds big off (.ifNatLE a b p₁ p₂))
    (hpc : s.pc = off)
    (hthen : (memOf s).natReg a ≤ (memOf s).natReg b →
      ∀ s₁, s₁.pc = off + 1 → memOf s₁ = memOf s →
        Exec big (off + 1) p₁.len k v target s₁ Q H b₁)
    (helse : (memOf s).natReg b < (memOf s).natReg a →
      ∀ s₁, s₁.pc = off + 2 + p₁.len → memOf s₁ = memOf s →
        Exec big (off + 2 + p₁.len) p₂.len k v target s₁ Q H b₂) :
    Exec big off (2 + p₁.len + p₂.len) k v target s Q H
      (if (memOf s).natReg a ≤ (memOf s).natReg b then b₁ + 2 else b₂ + 1) := by
  have hstep0 : step big k v target s =
      { s with pc := if (memOf s).natReg a ≤ (memOf s).natReg b then off + 1 else off + 2 + p₁.len } := by
    dsimp [step, memOf]
    rw [hpc, embeds_ifNatLE_head hemb]
    rfl
  by_cases hle : (memOf s).natReg a ≤ (memOf s).natReg b
  · simp only [hle, ↓reduceIte] at hstep0 ⊢
    rcases hthen hle { s with pc := off + 1 } rfl rfl with ⟨t₁, ht₁, hres₁⟩
    rcases hres₁ with ⟨hpc₁, hq₁⟩ | hh₁
    · refine ⟨1 + t₁ + 1, by omega, ?_⟩
      rw [iterate_add_apply', iterate_add_apply']
      simp only [Function.iterate_one, hstep0]
      have hj : step big k v target ((step big k v target)^[t₁] { s with pc := off + 1 }) =
          { ((step big k v target)^[t₁] { s with pc := off + 1 }) with pc := off + 2 + p₁.len + p₂.len } := by
        dsimp [step]
        rw [hpc₁, embeds_ifNatLE_jump hemb]
      rw [hj]
      exact Or.inl ⟨by simp; omega, hq₁⟩
    · refine ⟨1 + t₁, by omega, ?_⟩
      rw [iterate_add_apply']
      simp only [Function.iterate_one, hstep0]
      exact Or.inr hh₁
  · have hlt : (memOf s).natReg b < (memOf s).natReg a := Nat.lt_of_not_le hle
    simp only [hle, ↓reduceIte] at hstep0 ⊢
    rcases helse hlt { s with pc := off + 2 + p₁.len } rfl rfl with ⟨t₂, ht₂, hres₂⟩
    refine ⟨1 + t₂, by omega, ?_⟩
    rw [iterate_add_apply']
    simp only [Function.iterate_one, hstep0]
    rcases hres₂ with ⟨hpc₂, hq₂⟩ | hh₂
    · exact Or.inl ⟨by omega, hq₂⟩
    · exact Or.inr hh₂

lemma execU_ifNatLE {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {p₁ p₂ : Prog} {s : State} {Q : Mem → Prop} {H : State → Prop}
    (hemb : Embeds big off (.ifNatLE a b p₁ p₂))
    (hpc : s.pc = off)
    (hthen : (memOf s).natReg a ≤ (memOf s).natReg b →
      ∀ s₁, s₁.pc = off + 1 → memOf s₁ = memOf s →
        ExecU big (off + 1) p₁.len k v target s₁ Q H)
    (helse : (memOf s).natReg b < (memOf s).natReg a →
      ∀ s₁, s₁.pc = off + 2 + p₁.len → memOf s₁ = memOf s →
        ExecU big (off + 2 + p₁.len) p₂.len k v target s₁ Q H) :
    ExecU big off (2 + p₁.len + p₂.len) k v target s Q H := by
  by_cases hle : (memOf s).natReg a ≤ (memOf s).natReg b
  · rcases hthen hle { s with pc := off + 1 } rfl rfl with ⟨b₁, hb₁⟩
    exact ⟨if (memOf s).natReg a ≤ (memOf s).natReg b then b₁ + 2 else 1,
      exec_ifNatLE hemb hpc
        (fun _ s₁ hpc₁ hm₁ => by
          have : s₁ = { s with pc := off + 1 } := by
            cases s₁; cases s; simp [memOf] at hm₁ hpc₁; simp [hpc₁, hm₁]
          rw [this]; exact hb₁)
        (fun hlt _ _ _ => absurd hlt (not_lt.mpr hle))⟩
  · have hlt : (memOf s).natReg b < (memOf s).natReg a := Nat.lt_of_not_le hle
    rcases helse hlt { s with pc := off + 2 + p₁.len } rfl rfl with ⟨b₂, hb₂⟩
    exact ⟨if (memOf s).natReg a ≤ (memOf s).natReg b then 2 else b₂ + 1,
      exec_ifNatLE hemb hpc
        (fun h _ _ _ => absurd h hle)
        (fun _ s₁ hpc₁ hm₁ => by
          have : s₁ = { s with pc := off + 2 + p₁.len } := by
            cases s₁; cases s; simp [memOf] at hm₁ hpc₁; simp [hpc₁, hm₁]
          rw [this]; exact hb₂)⟩

lemma exec_ifRealLE {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {p₁ p₂ : Prog} {s : State} {Q : Mem → Prop} {H : State → Prop} {b₁ b₂ : ℕ}
    (hemb : Embeds big off (.ifRealLE a b p₁ p₂))
    (hpc : s.pc = off)
    (hthen : (memOf s).realReg a ≤ (memOf s).realReg b →
      ∀ s₁, s₁.pc = off + 1 → memOf s₁ = memOf s →
        Exec big (off + 1) p₁.len k v target s₁ Q H b₁)
    (helse : (memOf s).realReg b < (memOf s).realReg a →
      ∀ s₁, s₁.pc = off + 2 + p₁.len → memOf s₁ = memOf s →
        Exec big (off + 2 + p₁.len) p₂.len k v target s₁ Q H b₂) :
    Exec big off (2 + p₁.len + p₂.len) k v target s Q H
      (if (memOf s).realReg a ≤ (memOf s).realReg b then b₁ + 2 else b₂ + 1) := by
  have hstep0 : step big k v target s =
      { s with pc := if (memOf s).realReg a ≤ (memOf s).realReg b then off + 1 else off + 2 + p₁.len } := by
    dsimp [step, memOf]
    rw [hpc, embeds_ifRealLE_head hemb]
    rfl
  by_cases hle : (memOf s).realReg a ≤ (memOf s).realReg b
  · simp only [hle, ↓reduceIte] at hstep0 ⊢
    rcases hthen hle { s with pc := off + 1 } rfl rfl with ⟨t₁, ht₁, hres₁⟩
    rcases hres₁ with ⟨hpc₁, hq₁⟩ | hh₁
    · refine ⟨1 + t₁ + 1, by omega, ?_⟩
      rw [iterate_add_apply', iterate_add_apply']
      simp only [Function.iterate_one, hstep0]
      have hj : step big k v target ((step big k v target)^[t₁] { s with pc := off + 1 }) =
          { ((step big k v target)^[t₁] { s with pc := off + 1 }) with pc := off + 2 + p₁.len + p₂.len } := by
        dsimp [step]
        rw [hpc₁, embeds_ifRealLE_jump hemb]
      rw [hj]
      exact Or.inl ⟨by simp; omega, hq₁⟩
    · refine ⟨1 + t₁, by omega, ?_⟩
      rw [iterate_add_apply']
      simp only [Function.iterate_one, hstep0]
      exact Or.inr hh₁
  · have hlt : (memOf s).realReg b < (memOf s).realReg a := lt_of_not_ge hle
    simp only [hle, ↓reduceIte] at hstep0 ⊢
    rcases helse hlt { s with pc := off + 2 + p₁.len } rfl rfl with ⟨t₂, ht₂, hres₂⟩
    refine ⟨1 + t₂, by omega, ?_⟩
    rw [iterate_add_apply']
    simp only [Function.iterate_one, hstep0]
    rcases hres₂ with ⟨hpc₂, hq₂⟩ | hh₂
    · exact Or.inl ⟨by omega, hq₂⟩
    · exact Or.inr hh₂

lemma execU_ifRealLE {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {p₁ p₂ : Prog} {s : State} {Q : Mem → Prop} {H : State → Prop}
    (hemb : Embeds big off (.ifRealLE a b p₁ p₂))
    (hpc : s.pc = off)
    (hthen : (memOf s).realReg a ≤ (memOf s).realReg b →
      ∀ s₁, s₁.pc = off + 1 → memOf s₁ = memOf s →
        ExecU big (off + 1) p₁.len k v target s₁ Q H)
    (helse : (memOf s).realReg b < (memOf s).realReg a →
      ∀ s₁, s₁.pc = off + 2 + p₁.len → memOf s₁ = memOf s →
        ExecU big (off + 2 + p₁.len) p₂.len k v target s₁ Q H) :
    ExecU big off (2 + p₁.len + p₂.len) k v target s Q H := by
  by_cases hle : (memOf s).realReg a ≤ (memOf s).realReg b
  · rcases hthen hle { s with pc := off + 1 } rfl rfl with ⟨b₁, hb₁⟩
    exact ⟨if (memOf s).realReg a ≤ (memOf s).realReg b then b₁ + 2 else 1,
      exec_ifRealLE hemb hpc
        (fun _ s₁ hpc₁ hm₁ => by
          have : s₁ = { s with pc := off + 1 } := by
            cases s₁; cases s; simp [memOf] at hm₁ hpc₁; simp [hpc₁, hm₁]
          rw [this]; exact hb₁)
        (fun hlt _ _ _ => absurd hlt (not_lt.mpr hle))⟩
  · have hlt : (memOf s).realReg b < (memOf s).realReg a := lt_of_not_ge hle
    rcases helse hlt { s with pc := off + 2 + p₁.len } rfl rfl with ⟨b₂, hb₂⟩
    exact ⟨if (memOf s).realReg a ≤ (memOf s).realReg b then 2 else b₂ + 1,
      exec_ifRealLE hemb hpc
        (fun h _ _ _ => absurd h hle)
        (fun _ s₁ hpc₁ hm₁ => by
          have : s₁ = { s with pc := off + 2 + p₁.len } := by
            cases s₁; cases s; simp [memOf] at hm₁ hpc₁; simp [hpc₁, hm₁]
          rw [this]; exact hb₂)⟩

lemma exec_ifNatLT {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {pThen pElse : Prog} {s : State} {Q : Mem → Prop} {H : State → Prop} {bThen bElse : ℕ}
    (hemb : Embeds big off (Prog.ifNatLT a b pThen pElse))
    (hpc : s.pc = off)
    (hthen : (memOf s).natReg a < (memOf s).natReg b →
      ∀ s₁, s₁.pc = off + 2 + pElse.len → memOf s₁ = memOf s →
        Exec big (off + 2 + pElse.len) pThen.len k v target s₁ Q H bThen)
    (helse : (memOf s).natReg b ≤ (memOf s).natReg a →
      ∀ s₁, s₁.pc = off + 1 → memOf s₁ = memOf s →
        Exec big (off + 1) pElse.len k v target s₁ Q H bElse) :
    Exec big off (Prog.ifNatLT a b pThen pElse).len k v target s Q H
      (if (memOf s).natReg a < (memOf s).natReg b then bThen + 1 else bElse + 2) := by
  have h := exec_ifNatLE hemb hpc helse hthen
  refine exec_mono h ?_ (fun _ hm => hm) (fun _ hs => hs)
  split_ifs <;> omega

lemma execU_ifNatLT {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {pThen pElse : Prog} {s : State} {Q : Mem → Prop} {H : State → Prop}
    (hemb : Embeds big off (Prog.ifNatLT a b pThen pElse))
    (hpc : s.pc = off)
    (hthen : (memOf s).natReg a < (memOf s).natReg b →
      ∀ s₁, s₁.pc = off + 2 + pElse.len → memOf s₁ = memOf s →
        ExecU big (off + 2 + pElse.len) pThen.len k v target s₁ Q H)
    (helse : (memOf s).natReg b ≤ (memOf s).natReg a →
      ∀ s₁, s₁.pc = off + 1 → memOf s₁ = memOf s →
        ExecU big (off + 1) pElse.len k v target s₁ Q H) :
    ExecU big off (Prog.ifNatLT a b pThen pElse).len k v target s Q H :=
  execU_ifNatLE hemb hpc helse hthen

lemma exec_ifRealLT {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {pThen pElse : Prog} {s : State} {Q : Mem → Prop} {H : State → Prop} {bThen bElse : ℕ}
    (hemb : Embeds big off (Prog.ifRealLT a b pThen pElse))
    (hpc : s.pc = off)
    (hthen : (memOf s).realReg a < (memOf s).realReg b →
      ∀ s₁, s₁.pc = off + 2 + pElse.len → memOf s₁ = memOf s →
        Exec big (off + 2 + pElse.len) pThen.len k v target s₁ Q H bThen)
    (helse : (memOf s).realReg b ≤ (memOf s).realReg a →
      ∀ s₁, s₁.pc = off + 1 → memOf s₁ = memOf s →
        Exec big (off + 1) pElse.len k v target s₁ Q H bElse) :
    Exec big off (Prog.ifRealLT a b pThen pElse).len k v target s Q H
      (if (memOf s).realReg a < (memOf s).realReg b then bThen + 1 else bElse + 2) := by
  have h := exec_ifRealLE hemb hpc helse hthen
  refine exec_mono h ?_ (fun _ hm => hm) (fun _ hs => hs)
  split_ifs with h1 h2
  · exfalso; linarith
  · exact le_rfl
  · exact le_rfl
  · exfalso; linarith

lemma exec_ifNatEq {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {pThen pElse : Prog} {s : State} {Q : Mem → Prop} {H : State → Prop} {bThen bElse : ℕ}
    (hemb : Embeds big off (Prog.ifNatEq a b pThen pElse))
    (hpc : s.pc = off)
    (hthen : (memOf s).natReg a = (memOf s).natReg b →
      ∀ s₁, s₁.pc = off + 2 → memOf s₁ = memOf s →
        Exec big (off + 2) pThen.len k v target s₁ Q H bThen)
    (helse : (memOf s).natReg a ≠ (memOf s).natReg b →
      ∀ off' s₁, Embeds big off' pElse → s₁.pc = off' → memOf s₁ = memOf s →
        Exec big off' pElse.len k v target s₁ Q H bElse) :
    Exec big off (Prog.ifNatEq a b pThen pElse).len k v target s Q H
      (if (memOf s).natReg a = (memOf s).natReg b then bThen + 4 else bElse + 3) := by
  have hinner_emb : Embeds big (off + 1) (.ifNatLE b a pThen pElse) := embeds_ifNatLE_then hemb
  have helse_outer : Embeds big (off + 2 + (Prog.ifNatLE b a pThen pElse).len) pElse :=
    embeds_ifNatLE_else hemb
  have helse_inner : Embeds big (off + 1 + 2 + pThen.len) pElse := embeds_ifNatLE_else hinner_emb
  have h := exec_ifNatLE hemb hpc
    (b₁ := if (memOf s).natReg b ≤ (memOf s).natReg a then bThen + 2 else bElse + 1)
    (b₂ := bElse)
    (fun hle s₁ hpc₁ hm₁ => by
      have h' := exec_ifNatLE hinner_emb hpc₁
        (b₁ := bThen) (b₂ := bElse)
        (fun hge s₂ hpc₂ hm₂ => hthen (le_antisymm hle (hm₁ ▸ hge)) s₂ hpc₂ (hm₂.trans hm₁))
        (fun hlt s₂ hpc₂ hm₂ => by
          rw [hm₁] at hlt
          exact helse (by omega) (off + 1 + 2 + pThen.len) s₂ helse_inner hpc₂ (hm₂.trans hm₁))
      rw [hm₁] at h'
      exact h')
    (fun hgt s₁ hpc₁ hm₁ =>
      helse (by omega) (off + 2 + (Prog.ifNatLE b a pThen pElse).len) s₁ helse_outer hpc₁ hm₁)
  refine exec_mono h ?_ (fun _ hm => hm) (fun _ hs => hs)
  split_ifs <;> omega

/-- Potential-function bounded `whileNatLT` execution rule.
    Each iteration with `natReg a < natReg b` has a dynamic cost `cost` satisfying
    `cost + 2 ≤ Φ m` and decreasing `Φ` by at least `cost + 2` on normal exit. -/
lemma exec_whileNatLT_potential
    {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {body : Prog} {Inv : Mem → Prop} {H : State → Prop} {Φ : Mem → ℕ}
    (hemb : Embeds big off (.whileNatLT a b body))
    (hstep : ∀ s, s.pc = off + 1 → Inv (memOf s) → (memOf s).natReg a < (memOf s).natReg b →
      ∃ cost, cost + 2 ≤ Φ (memOf s) ∧
        Exec big (off + 1) body.len k v target s
          (fun m' => Inv m' ∧ Φ m' + cost + 2 ≤ Φ (memOf s)) H cost) :
    ∀ n s, s.pc = off → Inv (memOf s) → Φ (memOf s) ≤ n →
      Exec big off (2 + body.len) k v target s
        (fun m' => Inv m' ∧ m'.natReg b ≤ m'.natReg a ∧ Φ m' ≤ Φ (memOf s)) H (Φ (memOf s) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hpc hInv hΦ
    have hstep0 : step big k v target s =
        { s with pc := if (memOf s).natReg b ≤ (memOf s).natReg a then off + 2 + body.len else off + 1 } := by
      dsimp [step, memOf]
      rw [hpc, embeds_whileNatLT_head hemb]
      rfl
    by_cases hle : (memOf s).natReg b ≤ (memOf s).natReg a
    · simp only [hle, ↓reduceIte] at hstep0
      refine ⟨1, by omega, Or.inl ?_⟩
      simp only [Function.iterate_one, hstep0]
      exact ⟨by omega, hInv, hle, le_rfl⟩
    · have hlt : (memOf s).natReg a < (memOf s).natReg b := Nat.lt_of_not_le hle
      simp only [hle, ↓reduceIte] at hstep0
      rcases hstep { s with pc := off + 1 } rfl hInv hlt with ⟨cost, hcost, hbody⟩
      simp only [memOf_with_pc] at hcost hbody
      rcases hbody with ⟨t₁, ht₁, hres₁⟩
      rcases hres₁ with ⟨hpc₁, hInv₁, hdrop⟩ | hh₁
      · set s₁ := (step big k v target)^[t₁] { s with pc := off + 1 }
        have hback : step big k v target s₁ = { s₁ with pc := off } := by
          dsimp [step]
          rw [hpc₁, embeds_whileNatLT_back hemb]
        have hltΦ : Φ (memOf s₁) < n := by omega
        rcases ih (Φ (memOf s₁)) hltΦ { s₁ with pc := off } rfl hInv₁ le_rfl with ⟨t₂, ht₂, hres₂⟩
        simp only [memOf_with_pc] at ht₂ hres₂
        refine ⟨1 + t₁ + 1 + t₂, by omega, ?_⟩
        rw [iterate_add_apply', iterate_add_apply', iterate_add_apply']
        simp only [Function.iterate_one, hstep0]
        change (let s' := (step big k v target)^[t₂] (step big k v target s₁)
          (s'.pc = off + (2 + body.len) ∧ Inv (memOf s') ∧ (memOf s').natReg b ≤ (memOf s').natReg a ∧
            Φ (memOf s') ≤ Φ (memOf s)) ∨ H s')
        rw [hback]
        rcases hres₂ with ⟨hpc₂, hInv₂, hle₂, hΦ₂⟩ | hh₂
        · exact Or.inl ⟨hpc₂, hInv₂, hle₂, by omega⟩
        · exact Or.inr hh₂
      · refine ⟨1 + t₁, by omega, ?_⟩
        rw [iterate_add_apply']
        simp only [Function.iterate_one, hstep0]
        exact Or.inr hh₁

/-- Constant-cost bounded `whileNatLT` specialization using a natural decreasing measure `M`. -/
lemma exec_whileNatLT_const
    {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {body : Prog} {Inv : Mem → Prop} {H : State → Prop} {M : Mem → ℕ} {cost : ℕ}
    (hemb : Embeds big off (.whileNatLT a b body))
    (hstep : ∀ s, s.pc = off + 1 → Inv (memOf s) → (memOf s).natReg a < (memOf s).natReg b →
      1 ≤ M (memOf s) ∧
      Exec big (off + 1) body.len k v target s
        (fun m' => Inv m' ∧ M m' + 1 ≤ M (memOf s)) H cost)
    {s : State} (hpc : s.pc = off) (hInv : Inv (memOf s)) :
    Exec big off (2 + body.len) k v target s
      (fun m' => Inv m' ∧ m'.natReg b ≤ m'.natReg a) H (M (memOf s) * (cost + 2) + 1) := by
  have h := exec_whileNatLT_potential (Φ := fun m => M m * (cost + 2)) hemb
    (fun s₁ hpc₁ hInv₁ hlt₁ => by
      rcases hstep s₁ hpc₁ hInv₁ hlt₁ with ⟨hpos, hbody⟩
      refine ⟨cost, ?_, exec_mono hbody le_rfl (fun m' ⟨hI', hM'⟩ => ⟨hI', ?_⟩) (fun _ h => h)⟩
      · calc cost + 2 = 1 * (cost + 2) := (one_mul _).symm
          _ ≤ M (memOf s₁) * (cost + 2) := Nat.mul_le_mul_right _ hpos
      · calc M m' * (cost + 2) + cost + 2 = (M m' + 1) * (cost + 2) := by ring
          _ ≤ M (memOf s₁) * (cost + 2) := Nat.mul_le_mul_right _ hM')
    (M (memOf s) * (cost + 2)) s hpc hInv le_rfl
  exact exec_mono h le_rfl (fun m' ⟨hI', hle', _⟩ => ⟨hI', hle'⟩) (fun _ h => h)

/-- Unbounded `whileNatLT` rule using any strictly decreasing natural measure `M`. -/
lemma execU_whileNatLT_measure
    {big : List Instruction} {off a b k : ℕ} {v : ℕ → Vector} {target : Vector}
    {body : Prog} {Inv : Mem → Prop} {H : State → Prop} {M : Mem → ℕ}
    (hemb : Embeds big off (.whileNatLT a b body))
    (hstep : ∀ s, s.pc = off + 1 → Inv (memOf s) → (memOf s).natReg a < (memOf s).natReg b →
      ExecU big (off + 1) body.len k v target s
        (fun m' => Inv m' ∧ M m' < M (memOf s)) H) :
    ∀ n s, s.pc = off → Inv (memOf s) → M (memOf s) ≤ n →
      ExecU big off (2 + body.len) k v target s
        (fun m' => Inv m' ∧ m'.natReg b ≤ m'.natReg a) H := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hpc hInv hM
    have hstep0 : step big k v target s =
        { s with pc := if (memOf s).natReg b ≤ (memOf s).natReg a then off + 2 + body.len else off + 1 } := by
      dsimp [step, memOf]
      rw [hpc, embeds_whileNatLT_head hemb]
      rfl
    by_cases hle : (memOf s).natReg b ≤ (memOf s).natReg a
    · simp only [hle, ↓reduceIte] at hstep0
      refine ⟨1, 1, le_rfl, Or.inl ?_⟩
      simp only [Function.iterate_one, hstep0]
      exact ⟨by omega, hInv, hle⟩
    · have hlt : (memOf s).natReg a < (memOf s).natReg b := Nat.lt_of_not_le hle
      simp only [hle, ↓reduceIte] at hstep0
      rcases hstep { s with pc := off + 1 } rfl hInv hlt with ⟨b₁, t₁, ht₁, hres₁⟩
      simp only [memOf_with_pc] at hres₁
      rcases hres₁ with ⟨hpc₁, hInv₁, hdrop⟩ | hh₁
      · set s₁ := (step big k v target)^[t₁] { s with pc := off + 1 }
        have hback : step big k v target s₁ = { s₁ with pc := off } := by
          dsimp [step]
          rw [hpc₁, embeds_whileNatLT_back hemb]
        have hltM : M (memOf s₁) < n := by omega
        rcases ih (M (memOf s₁)) hltM { s₁ with pc := off } rfl hInv₁ le_rfl with ⟨b₂, t₂, ht₂, hres₂⟩
        refine ⟨1 + t₁ + 1 + t₂, 1 + t₁ + 1 + t₂, le_rfl, ?_⟩
        rw [iterate_add_apply', iterate_add_apply', iterate_add_apply']
        simp only [Function.iterate_one, hstep0]
        change (let s' := (step big k v target)^[t₂] (step big k v target s₁)
          (s'.pc = off + (2 + body.len) ∧ Inv (memOf s') ∧ (memOf s').natReg b ≤ (memOf s').natReg a) ∨ H s')
        rw [hback]
        exact hres₂
      · refine ⟨1 + t₁, 1 + t₁, le_rfl, ?_⟩
        rw [iterate_add_apply']
        simp only [Function.iterate_one, hstep0]
        exact Or.inr hh₁

/-! ## Shared Register Constants -/

abbrev rK : ℕ := 0
abbrev rN : ℕ := 1
abbrev rZero : ℕ := 2
abbrev rOne : ℕ := 3
abbrev rBase : ℕ := 4
abbrev rrZero : ℕ := 0

/-! ## Combinatorial Preliminaries for General `n`-Selection -/

/-- Strictly increasing tuples in `{0, ..., k - 1}`. -/
def IsComb (k n : ℕ) (f : Fin n → ℕ) : Prop :=
  StrictMono f ∧ ∀ i : Fin n, f i < k

/-- Strict lexicographic order on `Fin n → ℕ`. -/
def LexLt {n : ℕ} (f g : Fin n → ℕ) : Prop :=
  ∃ j : Fin n, (∀ i : Fin n, i < j → f i = g i) ∧ f j < g j

lemma isComb_ge_index {k n : ℕ} {f : Fin n → ℕ} (hf : IsComb k n f) (i : Fin n) :
    i.val ≤ f i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩ :=
      hf.1 (show (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
    have hle : m ≤ f ⟨m, by omega⟩ := ih (by omega)
    dsimp only
    omega

lemma isComb_le_max {k n : ℕ} {f : Fin n → ℕ} (hf : IsComb k n f) (i : Fin n) :
    f i + (n - 1 - i.val) < k := by
  have haux : ∀ d (m : ℕ) (hm : m + d < n), f ⟨m, by omega⟩ + d ≤ f ⟨m + d, hm⟩ := by
    intro d
    induction d with
    | zero => intro m hm; simp
    | succ d ih =>
      intro m hm
      have h1 := ih m (by omega)
      have h2 : f ⟨m + d, by omega⟩ < f ⟨m + (d + 1), hm⟩ :=
        hf.1 (show (⟨m + d, by omega⟩ : Fin n) < ⟨m + (d + 1), hm⟩ by simp [Fin.lt_def])
      omega
  have h1 : f i + (n - 1 - i.val) ≤ f ⟨i.val + (n - 1 - i.val), by omega⟩ :=
    haux (n - 1 - i.val) i.val (by omega)
  have h2 := hf.2 ⟨i.val + (n - 1 - i.val), by omega⟩
  omega

lemma isComb_le_top {k n : ℕ} {f : Fin n → ℕ} (hf : IsComb k n f) (i : Fin n) :
    f i ≤ k - n + i.val := by
  have h := isComb_le_max hf i
  omega

lemma no_comb_lt_init {k n : ℕ} {f : Fin n → ℕ} (hf : IsComb k n f) :
    ¬ LexLt f (fun i => i.val) := by
  rintro ⟨j, _, hlt⟩
  have hge := isComb_ge_index hf j
  dsimp only at hlt
  omega

lemma no_comb_gt_top {k n : ℕ} {f c : Fin n → ℕ} (hf : IsComb k n f)
    (htop : ∀ i : Fin n, k - n + i.val ≤ c i) :
    ¬ LexLt c f := by
  rintro ⟨j, _, hlt⟩
  have h1 := htop j
  have h2 := isComb_le_top hf j
  omega

lemma lexLt_trichotomy {n : ℕ} (f g : Fin n → ℕ) :
    LexLt f g ∨ f = g ∨ LexLt g f := by
  by_cases h : f = g
  · exact Or.inr (Or.inl h)
  · have hex : ∃ m : ℕ, ∃ hm : m < n, f ⟨m, hm⟩ ≠ g ⟨m, hm⟩ := by
      by_contra hall
      push Not at hall
      apply h
      funext i
      exact hall i.val i.isLt
    classical
    let m := Nat.find hex
    have hm : ∃ hlt : m < n, f ⟨m, hlt⟩ ≠ g ⟨m, hlt⟩ := Nat.find_spec hex
    rcases hm with ⟨hlt, hne⟩
    have hmin : ∀ i : Fin n, i < ⟨m, hlt⟩ → f i = g i := by
      intro i hi
      by_contra hnei
      exact Nat.find_min hex hi ⟨i.isLt, hnei⟩
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact Or.inl ⟨⟨m, hlt⟩, hmin, hlt'⟩
    · exact Or.inr (Or.inr ⟨⟨m, hlt⟩, fun i hi => (hmin i hi).symm, hgt'⟩)

/-- Base-`k` integer encoding of a tuple `f : Fin n → ℕ` (most significant digit at `0`). -/
def baseVal (k : ℕ) : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 * k ^ n + baseVal k (fun i : Fin n => f i.succ)

lemma baseVal_lt (k : ℕ) {n : ℕ} {f : Fin n → ℕ} (hf : ∀ i, f i < k) :
    baseVal k f < k ^ n := by
  induction n with
  | zero => simp [baseVal]
  | succ n ih =>
    have h0 : f 0 < k := hf 0
    have hrest : baseVal k (fun i : Fin n => f i.succ) < k ^ n := ih (fun i => hf i.succ)
    have hmul : (f 0 + 1) * k ^ n ≤ k * k ^ n := Nat.mul_le_mul_right _ h0
    simp only [baseVal, pow_succ']
    linarith

lemma baseVal_strictMono_lex (k : ℕ) {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i < k) (hlex : LexLt f g) :
    baseVal k f < baseVal k g := by
  induction n with
  | zero =>
    rcases hlex with ⟨j, _, _⟩
    exact Fin.elim0 j
  | succ n ih =>
    rcases hlex with ⟨j, hpre, hlt⟩
    refine Fin.cases (motive := fun j => (∀ i < j, f i = g i) → f j < g j →
      baseVal k f < baseVal k g) ?_ ?_ j hpre hlt
    · intro _ hlt0
      have hrest : baseVal k (fun i : Fin n => f i.succ) < k ^ n := baseVal_lt k (fun i => hf i.succ)
      have hle : (f 0 + 1) * k ^ n ≤ g 0 * k ^ n := Nat.mul_le_mul_right _ hlt0
      simp only [baseVal]
      linarith
    · intro j' hpre' hlt'
      have h0 : f 0 = g 0 := hpre' 0 (Fin.succ_pos j')
      have hlex' : LexLt (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ) :=
        ⟨j', fun i hi => hpre' i.succ (Fin.succ_lt_succ_iff.mpr hi), hlt'⟩
      have hrest := ih (fun i => hf i.succ) hlex'
      simp only [baseVal, h0]
      omega

/-- Existence of a valid selection is equivalent to existence of a strictly increasing one. -/
lemma exists_valid_iff_isComb {k n : ℕ} {v : ℕ → Vector} {target : Vector} :
    (∃ f, Valid k n v target f) ↔
      ∃ f : Fin n → ℕ, IsComb k n f ∧ ∀ c, target c ≤ ∑ i, v (f i) c := by
  constructor
  · rintro ⟨f, hinj, hlt, hsum⟩
    let S : Finset ℕ := Finset.univ.image f
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let e : Fin n ↪o ℕ := S.orderEmbOfFin hcard
    refine ⟨fun i => e i, ⟨e.strictMono, ?_⟩, ?_⟩
    · intro i
      dsimp only
      have hmem : e i ∈ S := S.orderEmbOfFin_mem hcard i
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      rw [← hj]
      exact hlt j
    · intro c
      have himg : Finset.univ.image (fun i : Fin n => e i) = S := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact S.orderEmbOfFin_mem hcard i
        · intro hx
          have hmem : x ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact hx
          exact hmem
      have hsum_eq : ∑ i : Fin n, v (e i) c = ∑ i : Fin n, v (f i) c := by
        calc ∑ i : Fin n, v (e i) c
            = ∑ x ∈ Finset.univ.image (fun i : Fin n => e i), v x c :=
              (Finset.sum_image (f := fun x => v x c) (g := fun i : Fin n => e i)
                (fun a _ b _ h => e.injective h)).symm
          _ = ∑ x ∈ S, v x c := by rw [himg]
          _ = ∑ i : Fin n, v (f i) c :=
              Finset.sum_image (f := fun x => v x c) (g := f) (fun a _ b _ h => hinj h)
      rw [hsum_eq]
      exact hsum c
  · rintro ⟨f, hcomb, hsum⟩
    exact ⟨f, hcomb.1.injective, hcomb.2, hsum⟩

lemma not_exists_valid_of_lt {k n : ℕ} {v : ℕ → Vector} {target : Vector} (hkn : k < n) :
    ¬ ∃ f, Valid k n v target f := by
  rintro ⟨f, hinj, hlt, _⟩
  let g : Fin n → Fin k := fun i => ⟨f i, hlt i⟩
  have hginj : Function.Injective g := by
    intro a b hab
    exact hinj (congrArg Fin.val hab)
  have hle := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin] at hle
  omega

lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ c : Fin 3, P c := by
  intro c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2

/-! ## General Search Program (`n ≠ 5`, also valid for all `n`) -/

abbrev gDone : ℕ := 5
abbrev gI : ℕ := 6
abbrev gAddr : ℕ := 7
abbrev gVal : ℕ := 8
abbrev gJ : ℕ := 9
abbrev gLim : ℕ := 10
abbrev gFound : ℕ := 11
abbrev gKN : ℕ := 12
abbrev gPrev : ℕ := 13

abbrev grT0 : ℕ := 1
abbrev grT1 : ℕ := 2
abbrev grT2 : ℕ := 3
abbrev grS0 : ℕ := 4
abbrev grS1 : ℕ := 5
abbrev grS2 : ℕ := 6
abbrev grV0 : ℕ := 7
abbrev grV1 : ℕ := 8
abbrev grV2 : ℕ := 9

def progGenZero : Prog :=
  .seq (Prog.block [
    .readTarget grT0 0,
    .readTarget grT1 1,
    .readTarget grT2 2
  ])
  (.ifRealLE grT0 rrZero
    (.ifRealLE grT1 rrZero
      (.ifRealLE grT2 rrZero .accept .reject)
      .reject)
    .reject)

def progGenInit : Prog :=
  .seq (Prog.block [
    .natConst rOne 1,
    .natConst rBase 100,
    .natSub gKN rK rN,
    .natConst gDone 0,
    .natConst gI 0,
    .readTarget grT0 0,
    .readTarget grT1 1,
    .readTarget grT2 2
  ])
  (.whileNatLT gI rN (Prog.block [
    .natAdd gAddr rBase gI,
    .natStore gAddr gI,
    .natAdd gI gI rOne
  ]))

def progGenSum : Prog :=
  .seq (Prog.block [
    .realAdd grS0 rrZero rrZero,
    .realAdd grS1 rrZero rrZero,
    .realAdd grS2 rrZero rrZero,
    .natConst gI 0
  ])
  (.whileNatLT gI rN (Prog.block [
    .natAdd gAddr rBase gI,
    .natLoad gVal gAddr,
    .readPoint grV0 gVal 0,
    .realAdd grS0 grS0 grV0,
    .readPoint grV1 gVal 1,
    .realAdd grS1 grS1 grV1,
    .readPoint grV2 gVal 2,
    .realAdd grS2 grS2 grV2,
    .natAdd gI gI rOne
  ]))

def progGenOutput : Prog :=
  .seq (Prog.block [.natConst gI 0])
  (.whileNatLT gI rN (Prog.block [
    .natAdd gAddr rBase gI,
    .natLoad gVal gAddr,
    .output gI gVal,
    .natAdd gI gI rOne
  ]))

def progGenCheck : Prog :=
  .ifRealLE grT0 grS0
    (.ifRealLE grT1 grS1
      (.ifRealLE grT2 grS2 (.seq progGenOutput .accept) .empty)
      .empty)
    .empty

def progGenFindPivot : Prog :=
  .seq (Prog.block [
    .natConst gFound 0,
    .natConst gJ 0,
    .natConst gI 0
  ])
  (.whileNatLT gI rN (
    .seq (Prog.block [
      .natAdd gAddr rBase gI,
      .natLoad gVal gAddr,
      .natAdd gLim gKN gI
    ])
    (.seq (Prog.ifNatLT gVal gLim
      (Prog.block [
        .natConst gFound 1,
        .natAdd gJ gI rZero
      ])
      .empty)
    (Prog.block [.natAdd gI gI rOne]))
  ))

def progGenAdvance : Prog :=
  .seq progGenFindPivot
  (Prog.ifNatLT gFound rOne
    (Prog.block [.natConst gDone 1])
    (.seq (Prog.block [
      .natAdd gAddr rBase gJ,
      .natLoad gPrev gAddr,
      .natAdd gPrev gPrev rOne,
      .natStore gAddr gPrev,
      .natAdd gI gJ rOne
    ])
    (.whileNatLT gI rN (Prog.block [
      .natAdd gPrev gPrev rOne,
      .natAdd gAddr rBase gI,
      .natStore gAddr gPrev,
      .natAdd gI gI rOne
    ]))))

def progGenPos : Prog :=
  .seq progGenInit
  (.seq (.whileNatLT gDone rOne (.seq progGenSum (.seq progGenCheck progGenAdvance)))
    .reject)

def progGeneral : Prog :=
  .ifNatLE rN rZero progGenZero
    (Prog.ifNatLT rK rN .reject progGenPos)

/-! ## Correctness Proof for `progGeneral` -/

/-- Base register invariant preserved throughout `progGenPos`. -/
def GenBase (k n : ℕ) (target : Vector) (m : Mem) : Prop :=
  m.natReg rK = k ∧
  m.natReg rN = n ∧
  m.natReg rZero = 0 ∧
  m.natReg rOne = 1 ∧
  m.natReg rBase = 100 ∧
  m.natReg gKN = k - n ∧
  m.realReg rrZero = 0 ∧
  m.realReg grT0 = target 0 ∧
  m.realReg grT1 = target 1 ∧
  m.realReg grT2 = target 2

/-- Current combination stored in `natReg[100 + i]`. -/
def curComb (n : ℕ) (m : Mem) : Fin n → ℕ :=
  fun i => m.natReg (100 + i.val)

/-- Outer loop invariant for `progGenPos`. -/
def GenInv (k n : ℕ) (v : ℕ → Vector) (target : Vector) (m : Mem) : Prop :=
  GenBase k n target m ∧
  m.natReg gDone ≤ 1 ∧
  IsComb k n (curComb n m) ∧
  (m.natReg gDone = 0 →
    ∀ f : Fin n → ℕ, IsComb k n f → LexLt f (curComb n m) →
      ¬ ∀ c, target c ≤ ∑ i, v (f i) c) ∧
  (m.natReg gDone = 1 → ¬ ∃ f, Valid k n v target f)

/-- Strictly decreasing termination measure for the outer `progGenPos` loop. -/
def genMeasure (k n : ℕ) (m : Mem) : ℕ :=
  if m.natReg gDone = 0 then (k ^ n - baseVal k (curComb n m)) + 1 else 0

private lemma progGenZero_spec {big : List Instruction} {off k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGenZero) (hpc : s.pc = off)
    (hrz : (memOf s).realReg rrZero = 0) :
    ExecU big off progGenZero.len k v target s (fun _ => False) (CorrectAnswer big k 0 v target) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  refine execU_seq (execU_of_exec (exec_block (by rfl) hemb1 hpc
    (Q := fun m => m.realReg rrZero = 0 ∧ m.realReg grT0 = target 0 ∧
      m.realReg grT1 = target 1 ∧ m.realReg grT2 = target 2)
    (by simp [execBlock, instrMem, Mem.putReal, Function.update, hrz]))) ?_
  intro s₁ hpc₁ ⟨h0, ht0, ht1, ht2⟩
  refine execU_ifRealLE hemb2 hpc₁ ?_ ?_
  · intro hle0 s₂ hpc₂ hm₂
    have hemb3 := embeds_ifRealLE_then hemb2
    refine execU_ifRealLE hemb3 hpc₂ ?_ ?_
    · intro hle1 s₃ hpc₃ hm₃
      have hemb4 := embeds_ifRealLE_then hemb3
      refine execU_ifRealLE hemb4 hpc₃ ?_ ?_
      · intro hle2 s₄ hpc₄ hm₄
        refine execU_of_exec (exec_accept (embeds_ifRealLE_then hemb4) hpc₄ ?_)
        refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
        intro c
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        refine fin3_forall (P := fun c => target c ≤ 0) ?_ ?_ ?_ c
        · simpa [ht0, h0] using hle0
        · simpa [hm₂, ht1, h0] using hle1
        · simpa [hm₃, hm₂, ht2, h0] using hle2
      · intro hgt2 s₄ hpc₄ _
        refine execU_of_exec (exec_reject (embeds_ifRealLE_else hemb4) hpc₄ ?_)
        rintro ⟨f, _, _, hsum⟩
        have h2 := hsum 2
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at h2
        rw [hm₃, hm₂, ht2, h0] at hgt2
        linarith
    · intro hgt1 s₃ hpc₃ _
      refine execU_of_exec (exec_reject (embeds_ifRealLE_else hemb3) hpc₃ ?_)
      rintro ⟨f, _, _, hsum⟩
      have h1 := hsum 1
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
      rw [hm₂, ht1, h0] at hgt1
      linarith
  · intro hgt0 s₂ hpc₂ _
    refine execU_of_exec (exec_reject (embeds_ifRealLE_else hemb2) hpc₂ ?_)
    rintro ⟨f, _, _, hsum⟩
    have h0' := hsum 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0'
    rw [ht0, h0] at hgt0
    linarith

private lemma progGenInit_spec {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGenInit) (hpc : s.pc = off)
    (hkn : n ≤ k) (hK : (memOf s).natReg rK = k) (hN : (memOf s).natReg rN = n)
    (hZ : (memOf s).natReg rZero = 0) (hRZ : (memOf s).realReg rrZero = 0) :
    ExecU big off progGenInit.len k v target s
      (fun m => GenInv k n v target m ∧ m.natReg gDone = 0)
      (CorrectAnswer big k n v target) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let LoopInv : Mem → Prop := fun m =>
    GenBase k n target m ∧ m.natReg gDone = 0 ∧ m.natReg gI ≤ n ∧
    ∀ j < m.natReg gI, m.natReg (100 + j) = j
  refine execU_seq (execU_of_exec (exec_block (by rfl) hemb1 hpc (Q := LoopInv) ?_)) ?_
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals simp [execBlock, instrMem, Mem.putNat, Mem.putReal, Function.update, hK, hN, hZ, hRZ]
  · intro s₁ hpc₁ hInv₁
    refine execU_mono (execU_whileNatLT_measure (Inv := LoopInv) (M := fun m => n - m.natReg gI) hemb2
      (fun s₂ hpc₂ hI₂ hlt₂ => by
        refine execU_of_exec (exec_block (by rfl) (embeds_whileNatLT_body hemb2) hpc₂ ?_)
        rcases hI₂ with ⟨⟨hk, hn, hz, ho, hb, hkn', hrz, ht0, ht1, ht2⟩, hdone, hile, hfill⟩
        have hlt_n : (memOf s₂).natReg gI < n := by rw [hn] at hlt₂; exact hlt₂
        have hstep : ∀ x, (execBlock k v target
            [.natAdd gAddr rBase gI, .natStore gAddr gI, .natAdd gI gI rOne] (memOf s₂)).natReg x =
            if x = gI then (memOf s₂).natReg gI + 1
            else if x = 100 + (memOf s₂).natReg gI then (memOf s₂).natReg gI
            else if x = gAddr then 100 + (memOf s₂).natReg gI
            else (memOf s₂).natReg x := by
          intro x
          have h1 : instrMem k v target (.natAdd gAddr rBase gI) (memOf s₂) =
              (memOf s₂).putNat gAddr (100 + (memOf s₂).natReg gI) := by
            simp only [instrMem, hb]
          have h2 : instrMem k v target (.natStore gAddr gI)
              ((memOf s₂).putNat gAddr (100 + (memOf s₂).natReg gI)) =
              ((memOf s₂).putNat gAddr (100 + (memOf s₂).natReg gI)).putNat
                (100 + (memOf s₂).natReg gI) ((memOf s₂).natReg gI) := by
            simp only [instrMem, Mem.putNat, Function.update_self,
              Function.update_of_ne (by decide : gI ≠ gAddr)]
          have h3 : instrMem k v target (.natAdd gI gI rOne)
              (((memOf s₂).putNat gAddr (100 + (memOf s₂).natReg gI)).putNat
                (100 + (memOf s₂).natReg gI) ((memOf s₂).natReg gI)) =
              ((((memOf s₂).putNat gAddr (100 + (memOf s₂).natReg gI)).putNat
                (100 + (memOf s₂).natReg gI) ((memOf s₂).natReg gI)).putNat
                gI ((memOf s₂).natReg gI + 1)) := by
            have hne1 : gI ≠ 100 + (memOf s₂).natReg gI := by dsimp [gI]; omega
            have hne2 : rOne ≠ 100 + (memOf s₂).natReg gI := by dsimp [rOne]; omega
            simp only [instrMem, Mem.putNat, Function.update_of_ne hne1,
              Function.update_of_ne hne2, Function.update_of_ne (by decide : gI ≠ gAddr),
              Function.update_of_ne (by decide : rOne ≠ gAddr), ho]
          simp only [execBlock, h1, h2, h3]
          simp only [Mem.putNat, Function.update_apply]
        have hreal : (execBlock k v target
            [.natAdd gAddr rBase gI, .natStore gAddr gI, .natAdd gI gI rOne] (memOf s₂)).realReg =
            (memOf s₂).realReg := rfl
        refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
        · rw [hstep, if_neg (by decide), if_neg (by dsimp [rK]; omega), if_neg (by decide)]; exact hk
        · rw [hstep, if_neg (by decide), if_neg (by dsimp [rN]; omega), if_neg (by decide)]; exact hn
        · rw [hstep, if_neg (by decide), if_neg (by dsimp [rZero]; omega), if_neg (by decide)]; exact hz
        · rw [hstep, if_neg (by decide), if_neg (by dsimp [rOne]; omega), if_neg (by decide)]; exact ho
        · rw [hstep, if_neg (by decide), if_neg (by dsimp [rBase]; omega), if_neg (by decide)]; exact hb
        · rw [hstep, if_neg (by decide), if_neg (by dsimp [gKN]; omega), if_neg (by decide)]; exact hkn'
        · rw [hreal]; exact hrz
        · rw [hreal]; exact ht0
        · rw [hreal]; exact ht1
        · rw [hreal]; exact ht2
        · rw [hstep, if_neg (by decide), if_neg (by dsimp [gDone]; omega), if_neg (by decide)]; exact hdone
        · rw [hstep, if_pos rfl]; omega
        · intro j hj
          rw [hstep, if_pos rfl] at hj
          rw [hstep, if_neg (by dsimp [gI]; omega)]
          by_cases hjeq : 100 + j = 100 + (memOf s₂).natReg gI
          · rw [if_pos hjeq]; omega
          · rw [if_neg hjeq, if_neg (by dsimp [gAddr]; omega)]
            exact hfill j (by omega)
        · rw [hstep, if_pos rfl]; omega)
      (n - (memOf s₁).natReg gI) s₁ hpc₁ hInv₁ le_rfl) ?_ (fun _ h => h)
    intro m ⟨⟨hbase, hdone, hile, hfill⟩, hge⟩
    have hi_eq : m.natReg gI = n := by
      have := hbase.2.1
      omega
    have hcur : curComb n m = fun i : Fin n => i.val := by
      funext i
      exact hfill i.val (by omega)
    have hcomb : IsComb k n (curComb n m) := by
      rw [hcur]
      exact ⟨fun a b hab => hab, fun i => by dsimp only; have := i.isLt; omega⟩
    refine ⟨⟨hbase, by omega, hcomb, ?_, fun h => by omega⟩, hdone⟩
    intro _ f hf hlex
    rw [hcur] at hlex
    exact absurd hlex (no_comb_lt_init hf)

private lemma progGenSum_spec {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGenSum) (hpc : s.pc = off)
    (hBase : GenBase k n target (memOf s)) (hComb : IsComb k n (curComb n (memOf s)))
    (hDone : (memOf s).natReg gDone = 0) :
    ExecU big off progGenSum.len k v target s
      (fun m => GenBase k n target m ∧ m.natReg gDone = 0 ∧ curComb n m = curComb n (memOf s) ∧
        m.realReg grS0 = ∑ i : Fin n, v (curComb n (memOf s) i) 0 ∧
        m.realReg grS1 = ∑ i : Fin n, v (curComb n (memOf s) i) 1 ∧
        m.realReg grS2 = ∑ i : Fin n, v (curComb n (memOf s) i) 2)
      (CorrectAnswer big k n v target) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let C := curComb n (memOf s)
  let pSum : ℕ → Fin 3 → ℝ := fun t c => ∑ i : Fin n, if i.val < t then v (C i) c else 0
  have hpSum_zero : ∀ c, pSum 0 c = 0 := by intro c; simp [pSum]
  have hpSum_step : ∀ (t : ℕ) (ht : t < n) (c : Fin 3),
      pSum (t + 1) c = pSum t c + v (C ⟨t, ht⟩) c := by
    intro t ht c
    dsimp [pSum]
    have hdiff : ∀ i : Fin n,
        (if i.val < t + 1 then v (C i) c else 0) =
        (if i.val < t then v (C i) c else 0) + (if i = ⟨t, ht⟩ then v (C i) c else 0) := by
      intro i
      by_cases h1 : i.val < t
      · have hne : i ≠ ⟨t, ht⟩ := by intro heq; subst heq; dsimp at h1; omega
        simp [h1, Nat.lt_succ_of_lt h1, hne]
      · by_cases h2 : i = ⟨t, ht⟩
        · subst h2; simp
        · have h3 : ¬ i.val < t + 1 := by
            intro hlt
            apply h2
            exact Fin.ext (by dsimp; omega)
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun i _ => hdiff i), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hpSum_full : ∀ c, pSum n c = ∑ i : Fin n, v (C i) c := by
    intro c
    simp [pSum]
  let LoopInv : Mem → Prop := fun m =>
    GenBase k n target m ∧ m.natReg gDone = 0 ∧ curComb n m = C ∧ m.natReg gI ≤ n ∧
    m.realReg grS0 = pSum (m.natReg gI) 0 ∧
    m.realReg grS1 = pSum (m.natReg gI) 1 ∧
    m.realReg grS2 = pSum (m.natReg gI) 2
  refine execU_seq (execU_of_exec (exec_block (by rfl) hemb1 hpc (Q := LoopInv) ?_)) ?_
  · rcases hBase with ⟨hk, hn, hz, ho, hb, hkn, hrz, ht0, ht1, ht2⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp [execBlock, instrMem, Mem.putNat, Mem.putReal, Function.update,
      hk, hn, hz, ho, hb, hkn, hrz, ht0, ht1, ht2, hDone, hpSum_zero]
    · funext i
      simp only [curComb, C, Function.update_apply]
      rw [if_neg (by dsimp [gI]; omega)]
  · intro s₁ hpc₁ hInv₁
    refine execU_mono (execU_whileNatLT_measure (Inv := LoopInv) (M := fun m => n - m.natReg gI) hemb2
      (fun s₂ hpc₂ hI₂ hlt₂ => by
        refine execU_of_exec (exec_block (by rfl) (embeds_whileNatLT_body hemb2) hpc₂ ?_)
        rcases hI₂ with ⟨⟨hk, hn, hz, ho, hb, hkn, hrz, ht0, ht1, ht2⟩, hdone, hcur, hile, hs0, hs1, hs2⟩
        have hlt_n : (memOf s₂).natReg gI < n := by rw [hn] at hlt₂; exact hlt₂
        have hidx : (memOf s₂).natReg (100 + (memOf s₂).natReg gI) = C ⟨(memOf s₂).natReg gI, hlt_n⟩ := by
          have := congrFun hcur ⟨(memOf s₂).natReg gI, hlt_n⟩
          simpa [curComb] using this
        have hlt_k : C ⟨(memOf s₂).natReg gI, hlt_n⟩ < k := hComb.2 ⟨(memOf s₂).natReg gI, hlt_n⟩
        have hread_val : (memOf s₂).natReg (100 + (memOf s₂).natReg gI) < k := by rw [hidx]; exact hlt_k
        let isBody := [Instruction.natAdd gAddr rBase gI, .natLoad gVal gAddr,
          .readPoint grV0 gVal 0, .realAdd grS0 grS0 grV0,
          .readPoint grV1 gVal 1, .realAdd grS1 grS1 grV1,
          .readPoint grV2 gVal 2, .realAdd grS2 grS2 grV2,
          .natAdd gI gI rOne]
        have hnat : ∀ x, (execBlock k v target isBody (memOf s₂)).natReg x =
            if x = gI then (memOf s₂).natReg gI + 1
            else if x = gVal then (memOf s₂).natReg (100 + (memOf s₂).natReg gI)
            else if x = gAddr then 100 + (memOf s₂).natReg gI
            else (memOf s₂).natReg x := by
          intro x
          have hne : 100 + (memOf s₂).natReg gI ≠ gAddr := by dsimp [gAddr]; omega
          simp only [isBody, execBlock, instrMem, Mem.putNat, Mem.putReal, hb, ho,
            Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne (by decide : gI ≠ gVal),
            Function.update_of_ne (by decide : gI ≠ gAddr),
            Function.update_of_ne (by decide : rOne ≠ gVal),
            Function.update_of_ne (by decide : rOne ≠ gAddr),
            Function.update_apply]
        have hreal : ∀ x, (execBlock k v target isBody (memOf s₂)).realReg x =
            if x = grS2 then (memOf s₂).realReg grS2 + v (C ⟨(memOf s₂).natReg gI, hlt_n⟩) 2
            else if x = grV2 then v (C ⟨(memOf s₂).natReg gI, hlt_n⟩) 2
            else if x = grS1 then (memOf s₂).realReg grS1 + v (C ⟨(memOf s₂).natReg gI, hlt_n⟩) 1
            else if x = grV1 then v (C ⟨(memOf s₂).natReg gI, hlt_n⟩) 1
            else if x = grS0 then (memOf s₂).realReg grS0 + v (C ⟨(memOf s₂).natReg gI, hlt_n⟩) 0
            else if x = grV0 then v (C ⟨(memOf s₂).natReg gI, hlt_n⟩) 0
            else (memOf s₂).realReg x := by
          intro x
          have hne : 100 + (memOf s₂).natReg gI ≠ gAddr := by dsimp [gAddr]; omega
          simp only [isBody, execBlock, instrMem, Mem.putNat, Mem.putReal, hb,
            Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne (by decide : grS0 ≠ grV0),
            Function.update_of_ne (by decide : grS1 ≠ grV1),
            Function.update_of_ne (by decide : grS1 ≠ grS0),
            Function.update_of_ne (by decide : grS1 ≠ grV0),
            Function.update_of_ne (by decide : grS2 ≠ grV2),
            Function.update_of_ne (by decide : grS2 ≠ grS1),
            Function.update_of_ne (by decide : grS2 ≠ grV1),
            Function.update_of_ne (by decide : grS2 ≠ grS0),
            Function.update_of_ne (by decide : grS2 ≠ grV0),
            hidx, if_pos hlt_k]
          simp only [Function.update_apply]
        refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hnat]; simp [hk]
        · rw [hnat]; simp [hn]
        · rw [hnat]; simp [hz]
        · rw [hnat]; simp [ho]
        · rw [hnat]; simp [hb]
        · rw [hnat]; simp [hkn]
        · rw [hreal]; simp [hrz]
        · rw [hreal]; simp [ht0]
        · rw [hreal]; simp [ht1]
        · rw [hreal]; simp [ht2]
        · rw [hnat]; simp [hdone]
        · funext i; dsimp only [curComb]
          rw [hnat, if_neg (by dsimp [gI]; omega), if_neg (by dsimp [gVal]; omega),
            if_neg (by dsimp [gAddr]; omega)]
          exact congrFun hcur i
        · rw [hnat, if_pos rfl]; omega
        · rw [hreal, hnat, if_pos rfl, if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_neg (by decide), if_pos rfl, hs0, hpSum_step _ hlt_n 0]
        · rw [hreal, hnat, if_pos rfl, if_neg (by decide), if_neg (by decide),
            if_pos rfl, hs1, hpSum_step _ hlt_n 1]
        · rw [hreal, hnat, if_pos rfl, if_pos rfl, hs2, hpSum_step _ hlt_n 2]
        · rw [hnat, if_pos rfl]; omega)
      (n - (memOf s₁).natReg gI) s₁ hpc₁ hInv₁ le_rfl) ?_ (fun _ h => h)
    intro m ⟨⟨hbase, hdone, hcur, hile, hs0, hs1, hs2⟩, hge⟩
    have hi_eq : m.natReg gI = n := by have := hbase.2.1; omega
    rw [hi_eq, hpSum_full] at hs0
    rw [hi_eq, hpSum_full] at hs1
    rw [hi_eq, hpSum_full] at hs2
    exact ⟨hbase, hdone, hcur, hs0, hs1, hs2⟩

private lemma progGenOutput_spec {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGenOutput) (hpc : s.pc = off)
    (hBase : GenBase k n target (memOf s)) :
    ExecU big off progGenOutput.len k v target s
      (fun m => ∀ i : Fin n, m.result i.val = curComb n (memOf s) i)
      (CorrectAnswer big k n v target) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let C := curComb n (memOf s)
  let LoopInv : Mem → Prop := fun m =>
    m.natReg rN = n ∧ m.natReg rOne = 1 ∧ m.natReg rBase = 100 ∧
    curComb n m = C ∧ m.natReg gI ≤ n ∧
    ∀ j < m.natReg gI, m.result j = m.natReg (100 + j)
  refine execU_seq (execU_of_exec (exec_block (by rfl) hemb1 hpc (Q := LoopInv) ?_)) ?_
  · rcases hBase with ⟨_, hn, _, ho, hb, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [execBlock, instrMem, Mem.putNat, Function.update, hn]
    · simp [execBlock, instrMem, Mem.putNat, Function.update, ho]
    · simp [execBlock, instrMem, Mem.putNat, Function.update, hb]
    · funext i
      simp only [curComb, C, execBlock, instrMem, Mem.putNat, Function.update_apply]
      rw [if_neg (by dsimp [gI]; omega)]
    · simp [execBlock, instrMem, Mem.putNat, Function.update]
    · simp [execBlock, instrMem, Mem.putNat, Function.update]
  · intro s₁ hpc₁ hInv₁
    refine execU_mono (execU_whileNatLT_measure (Inv := LoopInv) (M := fun m => n - m.natReg gI) hemb2
      (fun s₂ hpc₂ hI₂ hlt₂ => by
        refine execU_of_exec (exec_block (by rfl) (embeds_whileNatLT_body hemb2) hpc₂ ?_)
        rcases hI₂ with ⟨hn, ho, hb, hcur, hile, hout⟩
        have hlt_n : (memOf s₂).natReg gI < n := by rw [hn] at hlt₂; exact hlt₂
        let isBody := [Instruction.natAdd gAddr rBase gI, .natLoad gVal gAddr,
          .output gI gVal, .natAdd gI gI rOne]
        have hnat : ∀ x, (execBlock k v target isBody (memOf s₂)).natReg x =
            if x = gI then (memOf s₂).natReg gI + 1
            else if x = gVal then (memOf s₂).natReg (100 + (memOf s₂).natReg gI)
            else if x = gAddr then 100 + (memOf s₂).natReg gI
            else (memOf s₂).natReg x := by
          intro x
          have hne : 100 + (memOf s₂).natReg gI ≠ gAddr := by dsimp [gAddr]; omega
          simp only [isBody, execBlock, instrMem, Mem.putNat, Mem.putResult, hb, ho,
            Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne (by decide : gI ≠ gVal),
            Function.update_of_ne (by decide : gI ≠ gAddr),
            Function.update_of_ne (by decide : rOne ≠ gVal),
            Function.update_of_ne (by decide : rOne ≠ gAddr),
            Function.update_apply]
        have hres : ∀ x, (execBlock k v target isBody (memOf s₂)).result x =
            if x = (memOf s₂).natReg gI then (memOf s₂).natReg (100 + (memOf s₂).natReg gI)
            else (memOf s₂).result x := by
          intro x
          have hne : 100 + (memOf s₂).natReg gI ≠ gAddr := by dsimp [gAddr]; omega
          simp only [isBody, execBlock, instrMem, Mem.putNat, Mem.putResult, hb, ho,
            Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne (by decide : gI ≠ gVal),
            Function.update_of_ne (by decide : gI ≠ gAddr),
            Function.update_apply]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hnat]; simp [hn]
        · rw [hnat]; simp [ho]
        · rw [hnat]; simp [hb]
        · funext i; dsimp only [curComb]
          rw [hnat, if_neg (by dsimp [gI]; omega), if_neg (by dsimp [gVal]; omega),
            if_neg (by dsimp [gAddr]; omega)]
          exact congrFun hcur i
        · rw [hnat, if_pos rfl]; omega
        · intro j hj
          rw [hnat, if_pos rfl] at hj
          rw [hnat, if_neg (by dsimp [gI]; omega), if_neg (by dsimp [gVal]; omega),
            if_neg (by dsimp [gAddr]; omega), hres]
          by_cases hjeq : j = (memOf s₂).natReg gI
          · rw [if_pos hjeq, hjeq]
          · rw [if_neg hjeq]; exact hout j (by omega)
        · rw [hnat, if_pos rfl]; omega)
      (n - (memOf s₁).natReg gI) s₁ hpc₁ hInv₁ le_rfl) ?_ (fun _ h => h)
    intro m ⟨⟨hn, _, _, hcur, hile, hout⟩, hge⟩
    have hi_eq : m.natReg gI = n := by omega
    intro i
    rw [hout i.val (by omega)]
    exact congrFun hcur i

private lemma progGenCheck_spec {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGenCheck) (hpc : s.pc = off)
    (hBase : GenBase k n target (memOf s)) (hComb : IsComb k n (curComb n (memOf s)))
    (hs0 : (memOf s).realReg grS0 = ∑ i : Fin n, v (curComb n (memOf s) i) 0)
    (hs1 : (memOf s).realReg grS1 = ∑ i : Fin n, v (curComb n (memOf s) i) 1)
    (hs2 : (memOf s).realReg grS2 = ∑ i : Fin n, v (curComb n (memOf s) i) 2) :
    ExecU big off progGenCheck.len k v target s
      (fun m => m = memOf s ∧ ¬ ∀ c, target c ≤ ∑ i : Fin n, v (curComb n (memOf s) i) c)
      (CorrectAnswer big k n v target) := by
  have ht0 := hBase.2.2.2.2.2.2.2.1
  have ht1 := hBase.2.2.2.2.2.2.2.2.1
  have ht2 := hBase.2.2.2.2.2.2.2.2.2
  refine execU_ifRealLE hemb hpc ?_ ?_
  · intro hle0 s₁ hpc₁ hm₁
    have hemb1 := embeds_ifRealLE_then hemb
    refine execU_ifRealLE hemb1 hpc₁ ?_ ?_
    · intro hle1 s₂ hpc₂ hm₂
      have hemb2 := embeds_ifRealLE_then hemb1
      refine execU_ifRealLE hemb2 hpc₂ ?_ ?_
      · intro hle2 s₃ hpc₃ hm₃
        have hemb3 := embeds_ifRealLE_then hemb2
        have hms3 : memOf s₃ = memOf s := hm₃.trans (hm₂.trans hm₁)
        refine execU_seq (progGenOutput_spec (embeds_seq_left hemb3) hpc₃ (hms3.symm ▸ hBase)) ?_
        intro s₄ hpc₄ hout
        refine execU_of_exec (exec_accept (embeds_seq_right hemb3) hpc₄ ?_)
        have hfun : (fun i : Fin n => (memOf s₄).result i.val) = curComb n (memOf s) := by
          funext i
          rw [hout i, hms3]
        rw [hfun]
        refine ⟨hComb.1.injective, hComb.2, fin3_forall (P := fun c => target c ≤ ∑ i, v (curComb n (memOf s) i) c) ?_ ?_ ?_⟩
        · simpa [ht0, hs0] using hle0
        · simpa [hm₁, ht1, hs1] using hle1
        · simpa [hm₂, hm₁, ht2, hs2] using hle2
      · intro hgt2 s₃ hpc₃ hm₃
        refine execU_of_exec (exec_empty hpc₃ ⟨hm₃.trans (hm₂.trans hm₁), ?_⟩)
        intro hall
        have := hall 2
        rw [hm₂, hm₁, ht2, hs2] at hgt2
        linarith
    · intro hgt1 s₂ hpc₂ hm₂
      refine execU_of_exec (exec_empty hpc₂ ⟨hm₂.trans hm₁, ?_⟩)
      intro hall
      have := hall 1
      rw [hm₁, ht1, hs1] at hgt1
      linarith
  · intro hgt0 s₁ hpc₁ hm₁
    refine execU_of_exec (exec_empty hpc₁ ⟨hm₁, ?_⟩)
    intro hall
    have := hall 0
    rw [ht0, hs0] at hgt0
    linarith

private lemma progGenFindPivot_spec {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGenFindPivot) (hpc : s.pc = off)
    (hBase : GenBase k n target (memOf s)) (hDone : (memOf s).natReg gDone = 0) :
    ExecU big off progGenFindPivot.len k v target s
      (fun m => GenBase k n target m ∧ m.natReg gDone = 0 ∧ curComb n m = curComb n (memOf s) ∧
        m.natReg gFound ≤ 1 ∧
        (m.natReg gFound = 0 → ∀ i : Fin n, k - n + i.val ≤ curComb n (memOf s) i) ∧
        (m.natReg gFound = 1 → ∃ hj : m.natReg gJ < n,
          curComb n (memOf s) ⟨m.natReg gJ, hj⟩ < k - n + m.natReg gJ ∧
          ∀ i : Fin n, m.natReg gJ < i.val → k - n + i.val ≤ curComb n (memOf s) i))
      (CorrectAnswer big k n v target) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let C := curComb n (memOf s)
  let PivotState : ℕ → Mem → Prop := fun t m =>
    GenBase k n target m ∧ m.natReg gDone = 0 ∧ curComb n m = C ∧
    m.natReg gFound ≤ 1 ∧
    (m.natReg gFound = 0 → ∀ (i : Fin n), i.val < t → k - n + i.val ≤ C i) ∧
    (m.natReg gFound = 1 → ∃ hj : m.natReg gJ < t,
      ∃ hjn : m.natReg gJ < n,
      C ⟨m.natReg gJ, hjn⟩ < k - n + m.natReg gJ ∧
      ∀ (i : Fin n), m.natReg gJ < i.val → i.val < t → k - n + i.val ≤ C i)
  let LoopInv : Mem → Prop := fun m => m.natReg gI ≤ n ∧ PivotState (m.natReg gI) m
  refine execU_seq (execU_of_exec (exec_block (by rfl) hemb1 hpc (Q := LoopInv) ?_)) ?_
  · rcases hBase with ⟨hk, hn, hz, ho, hb, hkn, hrz, ht0, ht1, ht2⟩
    have hnat : ∀ x, (execBlock k v target
        [.natConst gFound 0, .natConst gJ 0, .natConst gI 0] (memOf s)).natReg x =
        if x = gI then 0 else if x = gJ then 0 else if x = gFound then 0 else (memOf s).natReg x := by
      intro x; simp only [execBlock, instrMem, Mem.putNat, Function.update_apply]
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnat]; simp
    · rw [hnat]; simp [hk]
    · rw [hnat]; simp [hn]
    · rw [hnat]; simp [hz]
    · rw [hnat]; simp [ho]
    · rw [hnat]; simp [hb]
    · rw [hnat]; simp [hkn]
    · exact hrz
    · exact ht0
    · exact ht1
    · exact ht2
    · rw [hnat]; simp [hDone]
    · funext i; dsimp only [curComb, C]
      rw [hnat, if_neg (by dsimp [gI]; omega), if_neg (by dsimp [gJ]; omega),
        if_neg (by dsimp [gFound]; omega)]
    · rw [hnat]; simp
    · intro _ i hi; rw [hnat] at hi; simp at hi
    · intro h1; rw [hnat] at h1; simp at h1
  · intro s₁ hpc₁ hInv₁
    refine execU_mono (execU_whileNatLT_measure (Inv := LoopInv) (M := fun m => n - m.natReg gI) hemb2
      (fun s₂ hpc₂ hI₂ hlt₂ => by
        have hbody := embeds_whileNatLT_body hemb2
        have hb1 := embeds_seq_left hbody
        have hb23 := embeds_seq_right hbody
        have hb2 := embeds_seq_left hb23
        have hb3 := embeds_seq_right hb23
        rcases hI₂ with ⟨hile₂, hB₂, hdone₂, hcur₂, hfle₂, hf0₂, hf1₂⟩
        rcases hB₂ with ⟨hk, hn, hz, ho, hb, hkn, hrz, ht0, ht1, ht2⟩
        let idx := (memOf s₂).natReg gI
        have hlt_n : idx < n := by rw [hn] at hlt₂; exact hlt₂
        have hci : (memOf s₂).natReg (100 + idx) = C ⟨idx, hlt_n⟩ := by
          have := congrFun hcur₂ ⟨idx, hlt_n⟩
          simpa [curComb, idx] using this
        refine execU_seq (execU_of_exec (exec_block (by rfl) hb1 hpc₂
          (Q := fun m => GenBase k n target m ∧ m.natReg gDone = 0 ∧ curComb n m = C ∧
            m.natReg gI = idx ∧ m.natReg gFound = (memOf s₂).natReg gFound ∧
            m.natReg gJ = (memOf s₂).natReg gJ ∧
            m.natReg gVal = C ⟨idx, hlt_n⟩ ∧
            m.natReg gLim = k - n + idx) ?_)) ?_
        · have hnat : ∀ x, (execBlock k v target
              [.natAdd gAddr rBase gI, .natLoad gVal gAddr, .natAdd gLim gKN gI] (memOf s₂)).natReg x =
              if x = gLim then k - n + idx
              else if x = gVal then C ⟨idx, hlt_n⟩
              else if x = gAddr then 100 + idx
              else (memOf s₂).natReg x := by
            intro x
            have hne : 100 + idx ≠ gAddr := by dsimp [gAddr]; omega
            simp only [execBlock, instrMem, Mem.putNat, hb, hkn, idx,
              Function.update_self, Function.update_of_ne hne,
              Function.update_of_ne (by decide : gKN ≠ gVal),
              Function.update_of_ne (by decide : gKN ≠ gAddr),
              Function.update_of_ne (by decide : gI ≠ gVal),
              Function.update_of_ne (by decide : gI ≠ gAddr),
              hci, Function.update_apply]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hnat]; simp [hk]
          · rw [hnat]; simp [hn]
          · rw [hnat]; simp [hz]
          · rw [hnat]; simp [ho]
          · rw [hnat]; simp [hb]
          · rw [hnat]; simp [hkn]
          · exact hrz
          · exact ht0
          · exact ht1
          · exact ht2
          · rw [hnat]; simp [hdone₂]
          · funext i; dsimp only [curComb]
            rw [hnat, if_neg (by dsimp [gLim]; omega), if_neg (by dsimp [gVal]; omega),
              if_neg (by dsimp [gAddr]; omega)]
            exact congrFun hcur₂ i
          · rw [hnat]; simp [idx]
          · rw [hnat]; simp
          · rw [hnat]; simp
          · rw [hnat]; simp
          · rw [hnat]; simp
        · intro s₃ hpc₃ ⟨hB₃, hdone₃, hcur₃, hi₃, hf₃, hj₃, hval₃, hlim₃⟩
          refine execU_seq (execU_ifNatLT hb2 hpc₃
            (Q := fun m => m.natReg gI = idx ∧ PivotState (idx + 1) m) ?_ ?_) ?_
          · intro hlt_vl s₄ hpc₄ hm₄
            have hclt : C ⟨idx, hlt_n⟩ < k - n + idx := by rw [hval₃, hlim₃] at hlt_vl; exact hlt_vl
            refine execU_of_exec (exec_block (by rfl) (embeds_ifNatLE_else hb2) hpc₄ ?_)
            rw [hm₄]
            rcases hB₃ with ⟨hk3, hn3, hz3, ho3, hb3', hkn3, hrz3, ht03, ht13, ht23⟩
            have hnat : ∀ x, (execBlock k v target
                [.natConst gFound 1, .natAdd gJ gI rZero] (memOf s₃)).natReg x =
                if x = gJ then idx else if x = gFound then 1 else (memOf s₃).natReg x := by
              intro x
              simp only [execBlock, instrMem, Mem.putNat, hi₃, hz3,
                Function.update_of_ne (by decide : gI ≠ gFound),
                Function.update_of_ne (by decide : rZero ≠ gFound),
                Nat.add_zero, Function.update_apply]
            refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hnat]; simp [hi₃]
            · rw [hnat]; simp [hk3]
            · rw [hnat]; simp [hn3]
            · rw [hnat]; simp [hz3]
            · rw [hnat]; simp [ho3]
            · rw [hnat]; simp [hb3']
            · rw [hnat]; simp [hkn3]
            · exact hrz3
            · exact ht03
            · exact ht13
            · exact ht23
            · rw [hnat]; simp [hdone₃]
            · funext i; dsimp only [curComb]
              rw [hnat, if_neg (by dsimp [gJ]; omega), if_neg (by dsimp [gFound]; omega)]
              exact congrFun hcur₃ i
            · rw [hnat]; simp
            · intro h0; rw [hnat] at h0; simp at h0
            · intro _
              have hj_eq : (execBlock k v target [.natConst gFound 1, .natAdd gJ gI rZero] (memOf s₃)).natReg gJ = idx := by
                rw [hnat, if_pos rfl]
              refine ⟨by rw [hj_eq]; omega, by rw [hj_eq]; exact hlt_n, ?_, ?_⟩
              · simp only [hj_eq]; exact hclt
              · intro i hi1 hi2; rw [hj_eq] at hi1; omega
          · intro hge_vl s₄ hpc₄ hm₄
            have hcge : k - n + idx ≤ C ⟨idx, hlt_n⟩ := by rw [hval₃, hlim₃] at hge_vl; exact hge_vl
            refine execU_of_exec (exec_empty hpc₄ ?_)
            rw [hm₄]
            refine ⟨hi₃, hB₃, hdone₃, hcur₃, by rw [hf₃]; exact hfle₂, ?_, ?_⟩
            · intro hf0' i hi
              by_cases hlt' : i.val < idx
              · exact hf0₂ (by rw [← hf₃]; exact hf0') i hlt'
              · have hieq : i = ⟨idx, hlt_n⟩ := Fin.ext (by dsimp only; omega)
                rw [hieq]; exact hcge
            · intro hf1'
              rcases hf1₂ (by rw [← hf₃]; exact hf1') with ⟨hjl, hjn, hcj, htail⟩
              refine ⟨by rw [hj₃]; omega, by rw [hj₃]; exact hjn, ?_, ?_⟩
              · simp only [hj₃]; exact hcj
              · intro i hi1 hi2
                rw [hj₃] at hi1
                by_cases hlt' : i.val < idx
                · exact htail i hi1 hlt'
                · have hieq : i = ⟨idx, hlt_n⟩ := Fin.ext (by dsimp only; omega)
                  rw [hieq]; exact hcge
          · intro s₄ hpc₄ ⟨hi₄, hB₄, hdone₄, hcur₄, hfle₄, hf0₄, hf1₄⟩
            refine execU_of_exec (exec_block (by rfl) hb3 hpc₄ ?_)
            rcases hB₄ with ⟨hk4, hn4, hz4, ho4, hb4, hkn4, hrz4, ht04, ht14, ht24⟩
            have hnat : ∀ x, (execBlock k v target [.natAdd gI gI rOne] (memOf s₄)).natReg x =
                if x = gI then idx + 1 else (memOf s₄).natReg x := by
              intro x; simp only [execBlock, instrMem, Mem.putNat, hi₄, ho4, Function.update_apply]
            have hgi_new : (execBlock k v target [.natAdd gI gI rOne] (memOf s₄)).natReg gI = idx + 1 := by
              rw [hnat, if_pos rfl]
            have hgf_new : (execBlock k v target [.natAdd gI gI rOne] (memOf s₄)).natReg gFound = (memOf s₄).natReg gFound := by
              rw [hnat, if_neg (by decide)]
            have hgj_new : (execBlock k v target [.natAdd gI gI rOne] (memOf s₄)).natReg gJ = (memOf s₄).natReg gJ := by
              rw [hnat, if_neg (by decide)]
            refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
            · rw [hgi_new]; omega
            · rw [hnat]; simp [hk4]
            · rw [hnat]; simp [hn4]
            · rw [hnat]; simp [hz4]
            · rw [hnat]; simp [ho4]
            · rw [hnat]; simp [hb4]
            · rw [hnat]; simp [hkn4]
            · exact hrz4
            · exact ht04
            · exact ht14
            · exact ht24
            · rw [hnat]; simp [hdone₄]
            · funext i; dsimp only [curComb]
              rw [hnat, if_neg (by dsimp [gI]; omega)]
              exact congrFun hcur₄ i
            · rw [hgf_new]; exact hfle₄
            · intro h0; rw [hgf_new] at h0; rw [hgi_new]; exact hf0₄ h0
            · intro h1; rw [hgf_new] at h1; rw [hgj_new, hgi_new]; exact hf1₄ h1
            · rw [hgi_new]; omega)
      (n - (memOf s₁).natReg gI) s₁ hpc₁ hInv₁ le_rfl) ?_ (fun _ h => h)
    intro m ⟨⟨hile, hB, hdone, hcur, hfle, hf0, hf1⟩, hge⟩
    have hi_eq : m.natReg gI = n := by have := hB.2.1; omega
    refine ⟨hB, hdone, hcur, hfle, ?_, ?_⟩
    · intro h0 i
      exact hf0 h0 i (by rw [hi_eq]; exact i.isLt)
    · intro h1
      rcases hf1 h1 with ⟨_, hjn, hcj, htail⟩
      exact ⟨hjn, hcj, fun i hi => htail i hi (by rw [hi_eq]; exact i.isLt)⟩

private lemma progGenAdvance_spec {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGenAdvance) (hpc : s.pc = off)
    (hInv : GenInv k n v target (memOf s)) (hDone : (memOf s).natReg gDone = 0)
    (hnotC : ¬ ∀ c, target c ≤ ∑ i : Fin n, v (curComb n (memOf s) i) c) :
    ExecU big off progGenAdvance.len k v target s
      (fun m => GenInv k n v target m ∧ genMeasure k n m < genMeasure k n (memOf s))
      (CorrectAnswer big k n v target) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  rcases hInv with ⟨hBase, _, hComb, hprev, _⟩
  let C := curComb n (memOf s)
  refine execU_seq (progGenFindPivot_spec hemb1 hpc hBase hDone) ?_
  intro s₁ hpc₁ ⟨hB₁, hdone₁, hcur₁, hfle₁, hf0₁, hf1₁⟩
  refine execU_ifNatLT hemb2 hpc₁ ?_ ?_
  · intro hfound_lt s₂ hpc₂ hm₂
    have hf0 : (memOf s₁).natReg gFound = 0 := by have := hB₁.2.2.2.1; omega
    have htop := hf0₁ hf0
    refine execU_of_exec (exec_block (by rfl) (embeds_ifNatLE_else hemb2) hpc₂ ?_)
    rw [hm₂]
    have hno : ¬ ∃ f, Valid k n v target f := by
      rw [exists_valid_iff_isComb]
      rintro ⟨f, hf, hsum⟩
      rcases lexLt_trichotomy f C with hlt | heq | hgt
      · exact hprev hDone f hf hlt hsum
      · rw [heq] at hsum; exact hnotC hsum
      · exact no_comb_gt_top hf htop hgt
    rcases hB₁ with ⟨hk, hn, hz, ho, hb, hkn, hrz, ht0, ht1, ht2⟩
    have hnat : ∀ x, (execBlock k v target [.natConst gDone 1] (memOf s₁)).natReg x =
        if x = gDone then 1 else (memOf s₁).natReg x := by
      intro x; simp only [execBlock, instrMem, Mem.putNat, Function.update_apply]
    have hcur_eq : curComb n (execBlock k v target [.natConst gDone 1] (memOf s₁)) = C := by
      funext i; dsimp only [curComb]; rw [hnat, if_neg (by dsimp [gDone]; omega)]; exact congrFun hcur₁ i
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hnat]; simp [hk]
    · rw [hnat]; simp [hn]
    · rw [hnat]; simp [hz]
    · rw [hnat]; simp [ho]
    · rw [hnat]; simp [hb]
    · rw [hnat]; simp [hkn]
    · exact hrz
    · exact ht0
    · exact ht1
    · exact ht2
    · rw [hnat]; simp
    · rw [hcur_eq]; exact hComb
    · intro h0; rw [hnat] at h0; simp at h0
    · intro _; exact hno
    · simp only [genMeasure, hnat, hDone, ↓reduceIte]
      norm_num
  · intro hfound_ge s₂ hpc₂ hm₂
    have hf1 : (memOf s₁).natReg gFound = 1 := by have := hB₁.2.2.2.1; omega
    rcases hf1₁ hf1 with ⟨hj, hcj_lt, htail_ge⟩
    let j := (memOf s₁).natReg gJ
    let cj := C ⟨j, hj⟩
    let C' : Fin n → ℕ := fun i => if i.val < j then C i else cj + 1 + (i.val - j)
    have hbody_emb := embeds_ifNatLE_then hemb2
    have hstep1_emb := embeds_seq_left hbody_emb
    have hloop_emb := embeds_seq_right hbody_emb
    let TailInv : Mem → Prop := fun m =>
      GenBase k n target m ∧ m.natReg gDone = 0 ∧
      j + 1 ≤ m.natReg gI ∧ m.natReg gI ≤ n ∧
      m.natReg gPrev = cj + (m.natReg gI - j) ∧
      (∀ i : Fin n, i.val < j → m.natReg (100 + i.val) = C i) ∧
      (∀ i : Fin n, j ≤ i.val → i.val < m.natReg gI →
        m.natReg (100 + i.val) = cj + 1 + (i.val - j))
    refine execU_seq (execU_of_exec (exec_block (by rfl) hstep1_emb hpc₂ (Q := TailInv) ?_)) ?_
    · rw [hm₂]
      rcases hB₁ with ⟨hk, hn, hz, ho, hb, hkn, hrz, ht0, ht1, ht2⟩
      have hcj_eq : (memOf s₁).natReg (100 + j) = cj := by
        exact congrFun hcur₁ ⟨j, hj⟩
      let isInit := [Instruction.natAdd gAddr rBase gJ, .natLoad gPrev gAddr,
        .natAdd gPrev gPrev rOne, .natStore gAddr gPrev, .natAdd gI gJ rOne]
      have hnat : ∀ x, (execBlock k v target isInit (memOf s₁)).natReg x =
          if x = gI then j + 1
          else if x = 100 + j then cj + 1
          else if x = gPrev then cj + 1
          else if x = gAddr then 100 + j
          else (memOf s₁).natReg x := by
        intro x
        have hne1 : 100 + j ≠ gAddr := by dsimp [gAddr]; omega
        have hne2 : gJ ≠ 100 + j := by dsimp [gJ]; omega
        have hne3 : rOne ≠ 100 + j := by dsimp [rOne]; omega
        have h1 : instrMem k v target (.natAdd gAddr rBase gJ) (memOf s₁) =
            (memOf s₁).putNat gAddr (100 + j) := by simp only [instrMem, hb, j]
        have h2 : instrMem k v target (.natLoad gPrev gAddr) ((memOf s₁).putNat gAddr (100 + j)) =
            ((memOf s₁).putNat gAddr (100 + j)).putNat gPrev cj := by
          simp only [instrMem, Mem.putNat, Function.update_self, Function.update_of_ne hne1, hcj_eq]
        have h3 : instrMem k v target (.natAdd gPrev gPrev rOne)
            (((memOf s₁).putNat gAddr (100 + j)).putNat gPrev cj) =
            ((((memOf s₁).putNat gAddr (100 + j)).putNat gPrev cj).putNat gPrev (cj + 1)) := by
          simp only [instrMem, Mem.putNat, Function.update_self,
            Function.update_of_ne (by decide : rOne ≠ gPrev),
            Function.update_of_ne (by decide : rOne ≠ gAddr), ho]
        have h4 : instrMem k v target (.natStore gAddr gPrev)
            ((((memOf s₁).putNat gAddr (100 + j)).putNat gPrev cj).putNat gPrev (cj + 1)) =
            (((((memOf s₁).putNat gAddr (100 + j)).putNat gPrev cj).putNat gPrev (cj + 1)).putNat
              (100 + j) (cj + 1)) := by
          simp only [instrMem, Mem.putNat, Function.update_self,
            Function.update_of_ne (by decide : gAddr ≠ gPrev)]
        have h5 : instrMem k v target (.natAdd gI gJ rOne)
            (((((memOf s₁).putNat gAddr (100 + j)).putNat gPrev cj).putNat gPrev (cj + 1)).putNat
              (100 + j) (cj + 1)) =
            ((((((memOf s₁).putNat gAddr (100 + j)).putNat gPrev cj).putNat gPrev (cj + 1)).putNat
              (100 + j) (cj + 1)).putNat gI (j + 1)) := by
          simp only [instrMem, Mem.putNat, Function.update_of_ne hne2, Function.update_of_ne hne3,
            Function.update_of_ne (by decide : gJ ≠ gPrev),
            Function.update_of_ne (by decide : gJ ≠ gAddr),
            Function.update_of_ne (by decide : rOne ≠ gPrev),
            Function.update_of_ne (by decide : rOne ≠ gAddr), ho, j]
        simp only [isInit, execBlock, h1, h2, h3, h4, h5]
        simp only [Mem.putNat, Function.update_apply]
        by_cases hx1 : x = gI <;> simp only [hx1, ↓reduceIte]
        by_cases hx2 : x = 100 + j <;> simp only [hx2, ↓reduceIte]
        by_cases hx3 : x = gPrev <;> simp only [hx3, ↓reduceIte]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hnat, if_neg (by decide), if_neg (by dsimp [rK]; omega), if_neg (by decide), if_neg (by decide)]; exact hk
      · rw [hnat, if_neg (by decide), if_neg (by dsimp [rN]; omega), if_neg (by decide), if_neg (by decide)]; exact hn
      · rw [hnat, if_neg (by decide), if_neg (by dsimp [rZero]; omega), if_neg (by decide), if_neg (by decide)]; exact hz
      · rw [hnat, if_neg (by decide), if_neg (by dsimp [rOne]; omega), if_neg (by decide), if_neg (by decide)]; exact ho
      · rw [hnat, if_neg (by decide), if_neg (by dsimp [rBase]; omega), if_neg (by decide), if_neg (by decide)]; exact hb
      · rw [hnat, if_neg (by decide), if_neg (by dsimp [gKN]; omega), if_neg (by decide), if_neg (by decide)]; exact hkn
      · exact hrz
      · exact ht0
      · exact ht1
      · exact ht2
      · rw [hnat, if_neg (by decide), if_neg (by dsimp [gDone]; omega), if_neg (by decide), if_neg (by decide)]; exact hdone₁
      · rw [hnat, if_pos rfl]
      · rw [hnat, if_pos rfl]; omega
      · rw [hnat, if_neg (by decide), if_neg (by dsimp [gPrev]; omega), if_pos rfl,
          hnat, if_pos rfl]; omega
      · intro i hi
        rw [hnat, if_neg (by dsimp [gI]; omega), if_neg (by omega),
          if_neg (by dsimp [gPrev]; omega), if_neg (by dsimp [gAddr]; omega)]
        exact congrFun hcur₁ i
      · intro i hi1 hi2
        rw [hnat, if_pos rfl] at hi2
        have hieq : i.val = j := by omega
        rw [hnat, if_neg (by dsimp [gI]; omega), if_pos (by omega)]
        omega
    · intro s₃ hpc₃ hTail₃
      refine execU_mono (execU_whileNatLT_measure (Inv := TailInv) (M := fun m => n - m.natReg gI)
        hloop_emb
        (fun s₄ hpc₄ hT₄ hlt₄ => by
          refine execU_of_exec (exec_block (by rfl) (embeds_whileNatLT_body hloop_emb) hpc₄ ?_)
          rcases hT₄ with ⟨⟨hk, hn, hz, ho, hb, hkn, hrz, ht0, ht1, ht2⟩, hdone, hjle, hile, hprev4, hpre, hpost⟩
          have hlt_n : (memOf s₄).natReg gI < n := by rw [hn] at hlt₄; exact hlt₄
          let isStep := [Instruction.natAdd gPrev gPrev rOne, .natAdd gAddr rBase gI,
            .natStore gAddr gPrev, .natAdd gI gI rOne]
          have hnat : ∀ x, (execBlock k v target isStep (memOf s₄)).natReg x =
              if x = gI then (memOf s₄).natReg gI + 1
              else if x = 100 + (memOf s₄).natReg gI then (memOf s₄).natReg gPrev + 1
              else if x = gAddr then 100 + (memOf s₄).natReg gI
              else if x = gPrev then (memOf s₄).natReg gPrev + 1
              else (memOf s₄).natReg x := by
            intro x
            have hne1 : gI ≠ 100 + (memOf s₄).natReg gI := by dsimp [gI]; omega
            have hne2 : rOne ≠ 100 + (memOf s₄).natReg gI := by dsimp [rOne]; omega
            have h1 : instrMem k v target (.natAdd gPrev gPrev rOne) (memOf s₄) =
                (memOf s₄).putNat gPrev ((memOf s₄).natReg gPrev + 1) := by simp only [instrMem, ho]
            have h2 : instrMem k v target (.natAdd gAddr rBase gI)
                ((memOf s₄).putNat gPrev ((memOf s₄).natReg gPrev + 1)) =
                (((memOf s₄).putNat gPrev ((memOf s₄).natReg gPrev + 1)).putNat
                  gAddr (100 + (memOf s₄).natReg gI)) := by
              simp only [instrMem, Mem.putNat,
                Function.update_of_ne (by decide : rBase ≠ gPrev),
                Function.update_of_ne (by decide : gI ≠ gPrev), hb]
            have h3 : instrMem k v target (.natStore gAddr gPrev)
                (((memOf s₄).putNat gPrev ((memOf s₄).natReg gPrev + 1)).putNat
                  gAddr (100 + (memOf s₄).natReg gI)) =
                ((((memOf s₄).putNat gPrev ((memOf s₄).natReg gPrev + 1)).putNat
                  gAddr (100 + (memOf s₄).natReg gI)).putNat
                  (100 + (memOf s₄).natReg gI) ((memOf s₄).natReg gPrev + 1)) := by
              simp only [instrMem, Mem.putNat, Function.update_self,
                Function.update_of_ne (by decide : gPrev ≠ gAddr)]
            have h4 : instrMem k v target (.natAdd gI gI rOne)
                ((((memOf s₄).putNat gPrev ((memOf s₄).natReg gPrev + 1)).putNat
                  gAddr (100 + (memOf s₄).natReg gI)).putNat
                  (100 + (memOf s₄).natReg gI) ((memOf s₄).natReg gPrev + 1)) =
                (((((memOf s₄).putNat gPrev ((memOf s₄).natReg gPrev + 1)).putNat
                  gAddr (100 + (memOf s₄).natReg gI)).putNat
                  (100 + (memOf s₄).natReg gI) ((memOf s₄).natReg gPrev + 1)).putNat
                  gI ((memOf s₄).natReg gI + 1)) := by
              simp only [instrMem, Mem.putNat, Function.update_of_ne hne1, Function.update_of_ne hne2,
                Function.update_of_ne (by decide : gI ≠ gAddr),
                Function.update_of_ne (by decide : gI ≠ gPrev),
                Function.update_of_ne (by decide : rOne ≠ gAddr),
                Function.update_of_ne (by decide : rOne ≠ gPrev), ho]
            simp only [isStep, execBlock, h1, h2, h3, h4]
            simp only [Mem.putNat, Function.update_apply]
          refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [rK]; omega), if_neg (by decide), if_neg (by decide)]; exact hk
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [rN]; omega), if_neg (by decide), if_neg (by decide)]; exact hn
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [rZero]; omega), if_neg (by decide), if_neg (by decide)]; exact hz
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [rOne]; omega), if_neg (by decide), if_neg (by decide)]; exact ho
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [rBase]; omega), if_neg (by decide), if_neg (by decide)]; exact hb
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [gKN]; omega), if_neg (by decide), if_neg (by decide)]; exact hkn
          · exact hrz
          · exact ht0
          · exact ht1
          · exact ht2
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [gDone]; omega), if_neg (by decide), if_neg (by decide)]; exact hdone
          · rw [hnat, if_pos rfl]; omega
          · rw [hnat, if_pos rfl]; omega
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [gPrev]; omega),
              if_neg (by decide), if_pos rfl, hnat, if_pos rfl]; omega
          · intro i hi
            rw [hnat, if_neg (by dsimp [gI]; omega), if_neg (by omega),
              if_neg (by dsimp [gAddr]; omega), if_neg (by dsimp [gPrev]; omega)]
            exact hpre i hi
          · intro i hi1 hi2
            rw [hnat, if_pos rfl] at hi2
            rw [hnat, if_neg (by dsimp [gI]; omega)]
            by_cases hjeq : 100 + i.val = 100 + (memOf s₄).natReg gI
            · rw [if_pos hjeq]; omega
            · rw [if_neg hjeq, if_neg (by dsimp [gAddr]; omega), if_neg (by dsimp [gPrev]; omega)]
              exact hpost i hi1 (by omega)
          · rw [hnat, if_pos rfl]; omega)
        (n - (memOf s₃).natReg gI) s₃ hpc₃ hTail₃ le_rfl) ?_ (fun _ h => h)
      intro m ⟨⟨hB_m, hdone_m, _, hile_m, _, hpre_m, hpost_m⟩, hge_m⟩
      have hi_eq : m.natReg gI = n := by have := hB_m.2.1; omega
      have hcur_eq : curComb n m = C' := by
        funext i
        dsimp only [curComb, C']
        by_cases hlt : i.val < j
        · rw [if_pos hlt]; exact hpre_m i hlt
        · rw [if_neg hlt]; exact hpost_m i (by omega) (by omega)
      have hkn : n ≤ k := by
        have h0n : 0 < n := by omega
        have hmax := isComb_le_max hComb ⟨0, h0n⟩
        dsimp only at hmax
        omega
      have hComb' : IsComb k n C' := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          dsimp only [C']
          by_cases hbj : b.val < j
          · rw [if_pos (by omega), if_pos hbj]; exact hComb.1 hab
          · by_cases haj : a.val < j
            · rw [if_pos haj, if_neg hbj]
              have hlt_cj : C a < cj := hComb.1 (show a < ⟨j, hj⟩ from haj)
              omega
            · rw [if_neg haj, if_neg hbj]
              have : a.val < b.val := hab
              omega
        · intro i
          dsimp only [C']
          by_cases hij : i.val < j
          · rw [if_pos hij]; exact hComb.2 i
          · rw [if_neg hij]
            have hi_lt := i.isLt
            have hcj_lt' : cj < k - n + j := hcj_lt
            omega
      have hLex_CC' : LexLt C C' := by
        refine ⟨⟨j, hj⟩, ?_, ?_⟩
        · intro i hi
          have hi' : i.val < j := hi
          dsimp only [C']
          rw [if_pos hi']
        · dsimp only [C', cj]
          rw [if_neg (lt_irrefl j)]
          omega
      have hno_before : ∀ f : Fin n → ℕ, IsComb k n f → LexLt f C' →
          ¬ ∀ c, target c ≤ ∑ i, v (f i) c := by
        intro f hf hlex hsum
        rcases hlex with ⟨p, hpre_p, hlt_p⟩
        by_cases hpj : p.val < j
        · apply hprev hDone f hf
          · refine ⟨p, ?_, ?_⟩
            · intro i hi
              have := hpre_p i hi
              dsimp only [C'] at this
              rwa [if_pos (by omega)] at this
            · dsimp only [C'] at hlt_p
              rwa [if_pos hpj] at hlt_p
          · exact hsum
        · by_cases hpeq : p.val = j
          · have hfp_lt : f p < cj + 1 := by
              dsimp only [C'] at hlt_p
              rw [if_neg hpj, hpeq, Nat.sub_self, Nat.add_zero] at hlt_p
              exact hlt_p
            have hcp_eq : C p = cj := by
              have : p = ⟨j, hj⟩ := by ext; exact hpeq
              rw [this]
            by_cases hfp_strict : f p < C p
            · apply hprev hDone f hf
              · refine ⟨p, ?_, hfp_strict⟩
                intro i hi
                have := hpre_p i hi
                dsimp only [C'] at this
                rwa [if_pos (by omega)] at this
              · exact hsum
            · have hfp_eq : f p = C p := by omega
              rcases lexLt_trichotomy f C with hlt_fc | heq_fc | hgt_fc
              · exact hprev hDone f hf hlt_fc hsum
              · rw [heq_fc] at hsum; exact hnotC hsum
              · rcases hgt_fc with ⟨q, hpre_q, hlt_q⟩
                have hqj : j < q.val := by
                  by_contra hqle
                  by_cases hqlt : q.val < j
                  · have hqp : q < p := show q.val < p.val by omega
                    have h1 := hpre_p q hqp
                    dsimp only [C'] at h1
                    rw [if_pos hqlt] at h1
                    omega
                  · have hqeq : q = p := Fin.ext (by omega)
                    rw [hqeq] at hlt_q
                    omega
                have h1 : k - n + q.val ≤ C q := htail_ge q hqj
                have h2 := isComb_le_top hf q
                omega
          · have hp_gt : j < p.val := by omega
            let p' : Fin n := ⟨p.val - 1, by omega⟩
            have hp'_lt : p' < p := show p'.val < p.val by dsimp [p']; omega
            have hfp' : f p' = C' p' := hpre_p p' hp'_lt
            have hinc : f p' < f p := hf.1 hp'_lt
            have hp'_val : C' p' = cj + 1 + (p.val - 1 - j) := by
              dsimp only [C', p']
              rw [if_neg (by omega)]
            have hp_val : C' p = cj + 1 + (p.val - j) := by
              dsimp only [C']
              rw [if_neg hpj]
            rw [hp'_val] at hfp'
            rw [hp_val] at hlt_p
            omega
      refine ⟨⟨hB_m, by omega, hcur_eq.symm ▸ hComb', ?_, fun h => by omega⟩, ?_⟩
      · intro _
        rw [hcur_eq]
        exact hno_before
      · simp only [genMeasure, hDone, hdone_m, ↓reduceIte, hcur_eq]
        have hbv_lt : baseVal k (curComb n (memOf s)) < baseVal k C' :=
          baseVal_strictMono_lex k hComb.2 hLex_CC'
        have hbv_bound : baseVal k C' < k ^ n := baseVal_lt k hComb'.2
        omega

private lemma progGenPos_spec {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGenPos) (hpc : s.pc = off)
    (hkn : n ≤ k) (hK : (memOf s).natReg rK = k) (hN : (memOf s).natReg rN = n)
    (hZ : (memOf s).natReg rZero = 0) (hRZ : (memOf s).realReg rrZero = 0) :
    ExecU big off progGenPos.len k v target s (fun _ => False) (CorrectAnswer big k n v target) := by
  have hemb1 := embeds_seq_left hemb
  have hemb23 := embeds_seq_right hemb
  have hemb2 := embeds_seq_left hemb23
  have hemb3 := embeds_seq_right hemb23
  refine execU_seq (progGenInit_spec hemb1 hpc hkn hK hN hZ hRZ) ?_
  intro s₁ hpc₁ ⟨hInv₁, _⟩
  refine execU_seq (execU_whileNatLT_measure (v := v) (Inv := GenInv k n v target) (M := genMeasure k n) hemb2
    (fun s₂ hpc₂ hInv₂ hlt₂ => by
      have hbody := embeds_whileNatLT_body hemb2
      have hb1 := embeds_seq_left hbody
      have hb23 := embeds_seq_right hbody
      have hb2 := embeds_seq_left hb23
      have hb3 := embeds_seq_right hb23
      have hdone₂ : (memOf s₂).natReg gDone = 0 := by have := hInv₂.1.2.2.2.1; omega
      refine execU_seq (progGenSum_spec hb1 hpc₂ hInv₂.1 hInv₂.2.2.1 hdone₂) ?_
      intro s₃ hpc₃ ⟨hB₃, hdone₃, hcur₃, hs0, hs1, hs2⟩
      have hComb₃ : IsComb k n (curComb n (memOf s₃)) := hcur₃.symm ▸ hInv₂.2.2.1
      have hInv₃ : GenInv k n v target (memOf s₃) := by
        refine ⟨hB₃, by omega, hComb₃, ?_, fun h => by omega⟩
        intro _
        rw [hcur₃]
        exact hInv₂.2.2.2.1 hdone₂
      have hm_eq : genMeasure k n (memOf s₃) = genMeasure k n (memOf s₂) := by
        simp only [genMeasure, hdone₂, hdone₃, hcur₃]
      refine execU_seq (progGenCheck_spec hb2 hpc₃ hB₃ hComb₃
        (by rw [hcur₃]; exact hs0) (by rw [hcur₃]; exact hs1) (by rw [hcur₃]; exact hs2)) ?_
      intro s₄ hpc₄ ⟨heq₄, hnotC⟩
      have hInv₄ : GenInv k n v target (memOf s₄) := heq₄.symm ▸ hInv₃
      have hdone₄ : (memOf s₄).natReg gDone = 0 := by rw [heq₄]; exact hdone₃
      have hnotC₄ : ¬ ∀ c, target c ≤ ∑ i : Fin n, v (curComb n (memOf s₄) i) c := by
        rw [heq₄]; exact hnotC
      refine execU_mono (progGenAdvance_spec hb3 hpc₄ hInv₄ hdone₄ hnotC₄) ?_ (fun _ h => h)
      intro m ⟨hIm, hltm⟩
      rw [heq₄, hm_eq] at hltm
      exact ⟨hIm, hltm⟩)
    (genMeasure k n (memOf s₁)) s₁ hpc₁ hInv₁ le_rfl) ?_
  intro s₂ hpc₂ ⟨hInv₂, hge₂⟩
  have hdone1 : (memOf s₂).natReg gDone = 1 := by
    have h1 := hInv₂.1.2.2.2.1
    have h2 := hInv₂.2.1
    omega
  exact execU_of_exec (exec_reject hemb3 hpc₂ (hInv₂.2.2.2.2 hdone1))

/-- `progGeneral` solves the problem for every `(k, n, v, target)` with no running-time constraint. -/
lemma progGeneral_spec {big : List Instruction} {off k n : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGeneral) (hpc : s.pc = off)
    (hK : (memOf s).natReg rK = k) (hN : (memOf s).natReg rN = n)
    (hZ : (memOf s).natReg rZero = 0) (hRZ : (memOf s).realReg rrZero = 0) :
    ExecU big off progGeneral.len k v target s (fun _ => False) (CorrectAnswer big k n v target) := by
  refine execU_ifNatLE hemb hpc ?_ ?_
  · intro hn0 s₁ hpc₁ hm₁
    have hn_eq : n = 0 := by rw [hN, hZ] at hn0; omega
    subst hn_eq
    exact progGenZero_spec (embeds_ifNatLE_then hemb) hpc₁ (hm₁.symm ▸ hRZ)
  · intro hnpos s₁ hpc₁ hm₁
    have hemb_else := embeds_ifNatLE_else hemb
    refine execU_ifNatLT hemb_else hpc₁ ?_ ?_
    · intro hkn s₂ hpc₂ _
      have hlt : k < n := by rw [hm₁, hK, hN] at hkn; exact hkn
      exact execU_of_exec (exec_reject (embeds_ifNatLE_else hemb_else) hpc₂ (not_exists_valid_of_lt hlt))
    · intro hkn s₂ hpc₂ hm₂
      have hle : n ≤ k := by rw [hm₁, hK, hN] at hkn; exact hkn
      have hms2 : memOf s₂ = memOf s := hm₂.trans hm₁
      exact progGenPos_spec (embeds_ifNatLE_then hemb_else) hpc₂ hle
        (hms2.symm ▸ hK) (hms2.symm ▸ hN) (hms2.symm ▸ hZ) (hms2.symm ▸ hRZ)

/-! ## Fast `n = 5` Register Map -/

abbrev fM : ℕ := 5
abbrev fSX : ℕ := 6
abbrev fFour : ℕ := 7
abbrev fFourM : ℕ := 8
abbrev fFive : ℕ := 9

abbrev fCb : ℕ := 10
abbrev fDs : ℕ := 11
abbrev fD1 : ℕ := 12
abbrev fD2 : ℕ := 13
abbrev fTwo : ℕ := 14
abbrev fSix : ℕ := 15

abbrev fSortL : ℕ := 16
abbrev fSortR : ℕ := 17
abbrev fSI : ℕ := 18
abbrev fSJ : ℕ := 19
abbrev fBest : ℕ := 20
abbrev fAddr1 : ℕ := 21
abbrev fAddr2 : ℕ := 22
abbrev fTmp1 : ℕ := 23
abbrev fTmp2 : ℕ := 24

abbrev fBaseP : ℕ := 25
abbrev fBlockEnd : ℕ := 26
abbrev fPtrX : ℕ := 27
abbrev fRowPtrY : ℕ := 28
abbrev fBaseQ : ℕ := 29
abbrev fCellEnd : ℕ := 30
abbrev fPtrY : ℕ := 31
abbrev fScanI : ℕ := 32
abbrev fScanEnd : ℕ := 33
abbrev fA : ℕ := 34
abbrev fB : ℕ := 35
abbrev fC : ℕ := 36
abbrev fD : ℕ := 37
abbrev fE : ℕ := 38
abbrev fOutIdx : ℕ := 39

abbrev frBest : ℕ := 1
abbrev frCur : ℕ := 2
abbrev frT0 : ℕ := 3
abbrev frT1 : ℕ := 4
abbrev frT2 : ℕ := 5
abbrev frR0 : ℕ := 6
abbrev frR1 : ℕ := 7
abbrev frR2 : ℕ := 8
abbrev frTmp0 : ℕ := 9
abbrev frTmp1 : ℕ := 10
abbrev frTmp2 : ℕ := 11
abbrev frMin : ℕ := 12
abbrev frMax : ℕ := 13

/-! ## Integer Ceiling Cube Root -/

private lemma cubeCeil_exists (k : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ k ≤ m ^ 3 := by
  refine ⟨k + 1, by omega, ?_⟩
  have h1 : (k + 1) ^ 3 = (k + 1) * (k + 1) * (k + 1) := by ring
  rw [h1]
  nlinarith

/-- Smallest positive integer `m ≥ 1` with `k ≤ m^3`. -/
noncomputable def cubeCeil (k : ℕ) : ℕ :=
  Nat.find (cubeCeil_exists k)

lemma cubeCeil_pos (k : ℕ) : 1 ≤ cubeCeil k :=
  (Nat.find_spec (cubeCeil_exists k)).1

lemma le_cubeCeil_cube (k : ℕ) : k ≤ (cubeCeil k) ^ 3 :=
  (Nat.find_spec (cubeCeil_exists k)).2

lemma lt_cubeCeil_cube_lt {k m : ℕ} (hm1 : 1 ≤ m) (hmlt : m < cubeCeil k) : m ^ 3 < k := by
  have hnot := Nat.find_min (cubeCeil_exists k) hmlt
  omega

lemma eq_cubeCeil {k m : ℕ} (hm1 : 1 ≤ m) (hge : k ≤ m ^ 3)
    (hmin : 1 < m → (m - 1) ^ 3 < k) : m = cubeCeil k := by
  have hle : cubeCeil k ≤ m := Nat.find_min' _ ⟨hm1, hge⟩
  by_contra hne
  have hlt : cubeCeil k < m := by omega
  have hpos : 1 ≤ cubeCeil k := cubeCeil_pos k
  have hmgt : 1 < m := by omega
  have h1 : cubeCeil k ≤ m - 1 := by omega
  have h2 : (cubeCeil k) ^ 3 ≤ (m - 1) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : k ≤ (cubeCeil k) ^ 3 := le_cubeCeil_cube k
  have h4 : (m - 1) ^ 3 < k := hmin hmgt
  omega

lemma cubeCeil_cube_le_eight_mul {k : ℕ} (hk : 1 ≤ k) : (cubeCeil k) ^ 3 ≤ 8 * k := by
  by_cases h1 : cubeCeil k = 1
  · rw [h1]; omega
  · have hpos := cubeCeil_pos k
    have hge2 : 2 ≤ cubeCeil k := by omega
    have hlt : (cubeCeil k - 1) ^ 3 < k :=
      lt_cubeCeil_cube_lt (by omega) (by omega)
    have h2 : cubeCeil k ≤ 2 * (cubeCeil k - 1) := by omega
    have h3 : (cubeCeil k) ^ 3 ≤ (2 * (cubeCeil k - 1)) ^ 3 := Nat.pow_le_pow_left h2 3
    have h4 : (2 * (cubeCeil k - 1)) ^ 3 = 8 * (cubeCeil k - 1) ^ 3 := by ring
    omega

/-! ## Array & Grid Invariants -/

/-- Index array stored in `natReg[100 + i]`. -/
def idxOf (m : Mem) (i : ℕ) : ℕ := m.natReg (100 + i)

/-- `idxOf m` is a permutation of `{0, ..., k - 1}`. -/
def IsIdxPerm (k : ℕ) (arr : ℕ → ℕ) : Prop :=
  (∀ i < k, arr i < k) ∧ (∀ i < k, ∀ j < k, arr i = arr j → i = j)

lemma isIdxPerm_surj {k : ℕ} {arr : ℕ → ℕ} (hp : IsIdxPerm k arr) :
    ∀ e < k, ∃ pos < k, arr pos = e := by
  let f : Fin k → Fin k := fun i => ⟨arr i.val, hp.1 i.val i.isLt⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (hp.2 a.val a.isLt b.val b.isLt (congrArg Fin.val hab))
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  intro e he
  rcases hfsurj ⟨e, he⟩ with ⟨pos, hpos⟩
  exact ⟨pos.val, pos.isLt, congrArg Fin.val hpos⟩

lemma isIdxPerm_swap {k a b : ℕ} {arr : ℕ → ℕ} (hp : IsIdxPerm k arr)
    (ha : a < k) (hb : b < k) :
    IsIdxPerm k (fun i => if i = a then arr b else if i = b then arr a else arr i) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    dsimp only
    split_ifs
    · exact hp.1 b hb
    · exact hp.1 a ha
    · exact hp.1 i hi
  · intro i hi j hj hij
    dsimp only at hij
    by_cases hab : a = b
    · subst hab
      have hs : ∀ x, (if x = a then arr a else arr x) = arr x := by
        intro x; split_ifs with h <;> [rw [h]; rfl]
      simp only [hs] at hij
      exact hp.2 i hi j hj hij
    · have hba : b ≠ a := Ne.symm hab
      by_cases hia : i = a
      · simp only [hia, ↓reduceIte] at hij
        by_cases hja : j = a
        · omega
        · by_cases hjb : j = b
          · simp only [hjb, hba, ↓reduceIte] at hij
            have := hp.2 b hb a ha hij; omega
          · simp only [hja, hjb, ↓reduceIte] at hij
            have := hp.2 b hb j hj hij; omega
      · by_cases hib : i = b
        · simp only [hib, hba, ↓reduceIte] at hij
          by_cases hja : j = a
          · simp only [hja, ↓reduceIte] at hij
            have := hp.2 a ha b hb hij; omega
          · by_cases hjb : j = b
            · omega
            · simp only [hja, hjb, ↓reduceIte] at hij
              have := hp.2 a ha j hj hij; omega
        · simp only [hia, hib, ↓reduceIte] at hij
          by_cases hja : j = a
          · simp only [hja, ↓reduceIte] at hij
            have := hp.2 i hi b hb hij; omega
          · by_cases hjb : j = b
            · simp only [hjb, hba, ↓reduceIte] at hij
              have := hp.2 i hi a ha hij; omega
            · simp only [hja, hjb, ↓reduceIte] at hij
              exact hp.2 i hi j hj hij

/-- Range `[L, R)` of `arr` is sorted ascending (`asc = true`) or descending (`asc = false`) on `axis`. -/
def RangeSorted (v : ℕ → Vector) (axis : Fin 3) (asc : Bool) (arr : ℕ → ℕ) (L R : ℕ) : Prop :=
  ∀ i j, L ≤ i → i ≤ j → j < R →
    if asc then v (arr i) axis ≤ v (arr j) axis else v (arr j) axis ≤ v (arr i) axis

/-- Scalar base invariant preserved throughout `progFive`. -/
def FiveBase (k : ℕ) (target : Vector) (m : Mem) : Prop :=
  m.natReg rK = k ∧
  m.natReg rN = 5 ∧
  m.natReg rZero = 0 ∧
  m.natReg rOne = 1 ∧
  m.natReg rBase = 100 ∧
  m.natReg fM = cubeCeil k ∧
  m.natReg fSX = (cubeCeil k) ^ 2 ∧
  m.natReg fFour = 4 ∧
  m.natReg fFourM = 4 * cubeCeil k ∧
  m.natReg fFive = 5 ∧
  m.realReg rrZero = 0 ∧
  m.realReg frT0 = target 0 ∧
  m.realReg frT1 = target 1 ∧
  m.realReg frT2 = target 2

/-- Complete specification of the built 2D-grid data structure before `GridQuery`. -/
def GridBuilt (k : ℕ) (v : ℕ → Vector) (target : Vector) (mem : Mem) : Prop :=
  let m := cubeCeil k
  let sx := m ^ 2
  FiveBase k target mem ∧
  IsIdxPerm k (idxOf mem) ∧
  (∀ p, p * sx < k →
    ∀ i, p * sx ≤ i → i < min ((p + 1) * sx) k →
      mem.realReg (100 + 4 * p) ≤ v (idxOf mem i) 0 ∧
      v (idxOf mem i) 0 ≤ mem.realReg (100 + 4 * p + 1)) ∧
  (∀ p₁ p₂, p₁ < p₂ → p₂ * sx < k →
    mem.realReg (100 + 4 * p₁ + 1) ≤ mem.realReg (100 + 4 * p₂)) ∧
  (∀ p, p * sx < k → ∀ q, q < m → p * sx + q * m < min ((p + 1) * sx) k →
    ∀ i, p * sx + q * m ≤ i → i < min (p * sx + (q + 1) * m) (min ((p + 1) * sx) k) →
      mem.realReg (100 + 4 * (p * m + q) + 2) ≤ v (idxOf mem i) 1 ∧
      v (idxOf mem i) 1 ≤ mem.realReg (100 + 4 * (p * m + q) + 3)) ∧
  (∀ p, p * sx < k → ∀ q₁ q₂, q₁ < q₂ → q₂ < m → p * sx + q₂ * m < min ((p + 1) * sx) k →
    mem.realReg (100 + 4 * (p * m + q₁) + 3) ≤ mem.realReg (100 + 4 * (p * m + q₂) + 2)) ∧
  (∀ p, p * sx < k → ∀ q, q < m → p * sx + q * m < min ((p + 1) * sx) k →
    RangeSorted v 2 false (idxOf mem)
      (p * sx + q * m) (min (p * sx + (q + 1) * m) (min ((p + 1) * sx) k)))

/-! ## Subprogram 1: Finite-Difference Cube Root (`O(k)` steps) -/

def progCubeRoot : Prog :=
  .seq (Prog.block [
    .natConst rOne 1,
    .natConst rBase 100,
    .natConst fFour 4,
    .natConst fFive 5,
    .natConst fTwo 2,
    .natConst fSix 6,
    .natConst fM 1,
    .natConst fSX 1,
    .natConst fCb 1,
    .natConst fDs 3,
    .natConst fD1 7,
    .natConst fD2 12,
    .readTarget frT0 0,
    .readTarget frT1 1,
    .readTarget frT2 2
  ])
  (.seq (.whileNatLT fCb rK (Prog.block [
    .natAdd fSX fSX fDs,
    .natAdd fDs fDs fTwo,
    .natAdd fCb fCb fD1,
    .natAdd fD1 fD1 fD2,
    .natAdd fD2 fD2 fSix,
    .natAdd fM fM rOne
  ]))
  (Prog.block [
    .natAdd fFourM fM fM,
    .natAdd fFourM fFourM fFourM
  ]))

lemma progCubeRoot_spec {big : List Instruction} {off k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off progCubeRoot) (hpc : s.pc = off)
    (hK : (memOf s).natReg rK = k) (hN : (memOf s).natReg rN = 5)
    (hZ : (memOf s).natReg rZero = 0) (hRZ : (memOf s).realReg rrZero = 0) :
    Exec big off progCubeRoot.len k v target s (FiveBase k target) H (8 * k + 20) := by
  have hemb1 := embeds_seq_left hemb
  have hemb23 := embeds_seq_right hemb
  have hemb2 := embeds_seq_left hemb23
  have hemb3 := embeds_seq_right hemb23
  let LoopInv : Mem → Prop := fun mem =>
    mem.natReg rK = k ∧ mem.natReg rN = 5 ∧ mem.natReg rZero = 0 ∧
    mem.natReg rOne = 1 ∧ mem.natReg rBase = 100 ∧ mem.natReg fFour = 4 ∧
    mem.natReg fFive = 5 ∧ mem.natReg fTwo = 2 ∧ mem.natReg fSix = 6 ∧
    mem.realReg rrZero = 0 ∧ mem.realReg frT0 = target 0 ∧
    mem.realReg frT1 = target 1 ∧ mem.realReg frT2 = target 2 ∧
    1 ≤ mem.natReg fM ∧
    mem.natReg fSX = (mem.natReg fM) ^ 2 ∧
    mem.natReg fCb = (mem.natReg fM) ^ 3 ∧
    mem.natReg fDs = 2 * mem.natReg fM + 1 ∧
    mem.natReg fD1 = 3 * (mem.natReg fM) ^ 2 + 3 * mem.natReg fM + 1 ∧
    mem.natReg fD2 = 6 * mem.natReg fM + 6 ∧
    (1 < mem.natReg fM → (mem.natReg fM - 1) ^ 3 < k)
  refine exec_mono (exec_seq (b₂ := 8 * k + 3) (exec_block (by rfl) hemb1 hpc (Q := LoopInv) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [execBlock, instrMem, Mem.putNat, Mem.putReal, Function.update, hK, hN, hZ, hRZ]
  · intro s₁ hpc₁ hInv₁
    have hwhile := exec_whileNatLT_const (k := k) (v := v) (target := target) (H := H)
      (Inv := LoopInv) (M := fun mem => k - mem.natReg fCb)
      (cost := 6) hemb2
      (fun s₂ hpc₂ hI₂ hlt₂ => by
        rcases hI₂ with ⟨hk, hn, hz, ho, hb, hf4, hf5, hf2, hf6, hrz, ht0, ht1, ht2,
          hm1, hsx, hcb, hds, hd1, hd2, hprev⟩
        have hlt_k : (memOf s₂).natReg fCb < k := by rw [hk] at hlt₂; exact hlt₂
        refine ⟨by omega, exec_block (by rfl) (embeds_whileNatLT_body hemb2) hpc₂ ?_⟩
        set m := (memOf s₂).natReg fM
        let isBody := [Instruction.natAdd fSX fSX fDs, .natAdd fDs fDs fTwo,
          .natAdd fCb fCb fD1, .natAdd fD1 fD1 fD2, .natAdd fD2 fD2 fSix, .natAdd fM fM rOne]
        have h1 : instrMem k v target (.natAdd fSX fSX fDs) (memOf s₂) =
            (memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1)) := by simp only [instrMem, hsx, hds]
        have h2 : instrMem k v target (.natAdd fDs fDs fTwo)
            ((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))) =
            ((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2) := by
          simp only [instrMem, Mem.putNat, Function.update_of_ne (by decide : fDs ≠ fSX),
            Function.update_of_ne (by decide : fTwo ≠ fSX), hds, hf2]
        have h3 : instrMem k v target (.natAdd fCb fCb fD1)
            (((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2)) =
            ((((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2)).putNat
              fCb (m ^ 3 + (3 * m ^ 2 + 3 * m + 1))) := by
          simp only [instrMem, Mem.putNat,
            Function.update_of_ne (by decide : fCb ≠ fDs),
            Function.update_of_ne (by decide : fCb ≠ fSX),
            Function.update_of_ne (by decide : fD1 ≠ fDs),
            Function.update_of_ne (by decide : fD1 ≠ fSX), hcb, hd1]
        have h4 : instrMem k v target (.natAdd fD1 fD1 fD2)
            ((((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2)).putNat
              fCb (m ^ 3 + (3 * m ^ 2 + 3 * m + 1))) =
            (((((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2)).putNat
              fCb (m ^ 3 + (3 * m ^ 2 + 3 * m + 1))).putNat
              fD1 (3 * m ^ 2 + 3 * m + 1 + (6 * m + 6))) := by
          simp only [instrMem, Mem.putNat,
            Function.update_of_ne (by decide : fD1 ≠ fCb),
            Function.update_of_ne (by decide : fD1 ≠ fDs),
            Function.update_of_ne (by decide : fD1 ≠ fSX),
            Function.update_of_ne (by decide : fD2 ≠ fCb),
            Function.update_of_ne (by decide : fD2 ≠ fDs),
            Function.update_of_ne (by decide : fD2 ≠ fSX), hd1, hd2]
        have h5 : instrMem k v target (.natAdd fD2 fD2 fSix)
            (((((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2)).putNat
              fCb (m ^ 3 + (3 * m ^ 2 + 3 * m + 1))).putNat
              fD1 (3 * m ^ 2 + 3 * m + 1 + (6 * m + 6))) =
            ((((((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2)).putNat
              fCb (m ^ 3 + (3 * m ^ 2 + 3 * m + 1))).putNat
              fD1 (3 * m ^ 2 + 3 * m + 1 + (6 * m + 6))).putNat
              fD2 (6 * m + 6 + 6)) := by
          simp only [instrMem, Mem.putNat,
            Function.update_of_ne (by decide : fD2 ≠ fD1),
            Function.update_of_ne (by decide : fD2 ≠ fCb),
            Function.update_of_ne (by decide : fD2 ≠ fDs),
            Function.update_of_ne (by decide : fD2 ≠ fSX),
            Function.update_of_ne (by decide : fSix ≠ fD1),
            Function.update_of_ne (by decide : fSix ≠ fCb),
            Function.update_of_ne (by decide : fSix ≠ fDs),
            Function.update_of_ne (by decide : fSix ≠ fSX), hd2, hf6]
        have h6 : instrMem k v target (.natAdd fM fM rOne)
            ((((((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2)).putNat
              fCb (m ^ 3 + (3 * m ^ 2 + 3 * m + 1))).putNat
              fD1 (3 * m ^ 2 + 3 * m + 1 + (6 * m + 6))).putNat
              fD2 (6 * m + 6 + 6)) =
            (((((((memOf s₂).putNat fSX (m ^ 2 + (2 * m + 1))).putNat fDs (2 * m + 1 + 2)).putNat
              fCb (m ^ 3 + (3 * m ^ 2 + 3 * m + 1))).putNat
              fD1 (3 * m ^ 2 + 3 * m + 1 + (6 * m + 6))).putNat
              fD2 (6 * m + 6 + 6)).putNat fM (m + 1)) := by
          simp only [instrMem, Mem.putNat,
            Function.update_of_ne (by decide : fM ≠ fD2),
            Function.update_of_ne (by decide : fM ≠ fD1),
            Function.update_of_ne (by decide : fM ≠ fCb),
            Function.update_of_ne (by decide : fM ≠ fDs),
            Function.update_of_ne (by decide : fM ≠ fSX),
            Function.update_of_ne (by decide : rOne ≠ fD2),
            Function.update_of_ne (by decide : rOne ≠ fD1),
            Function.update_of_ne (by decide : rOne ≠ fCb),
            Function.update_of_ne (by decide : rOne ≠ fDs),
            Function.update_of_ne (by decide : rOne ≠ fSX), ho]
          rfl
        have hnat : ∀ x, (execBlock k v target isBody (memOf s₂)).natReg x =
            if x = fM then m + 1
            else if x = fD2 then 6 * m + 6 + 6
            else if x = fD1 then 3 * m ^ 2 + 3 * m + 1 + (6 * m + 6)
            else if x = fCb then m ^ 3 + (3 * m ^ 2 + 3 * m + 1)
            else if x = fDs then 2 * m + 1 + 2
            else if x = fSX then m ^ 2 + (2 * m + 1)
            else (memOf s₂).natReg x := by
          intro x
          simp only [isBody, execBlock, h1, h2, h3, h4, h5, h6]
          simp only [Mem.putNat, Function.update_apply]
        have hreal : (execBlock k v target isBody (memOf s₂)).realReg = (memOf s₂).realReg := by
          simp only [isBody, execBlock, h1, h2, h3, h4, h5, h6]; rfl
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hnat]; simp [hk]
        · rw [hnat]; simp [hn]
        · rw [hnat]; simp [hz]
        · rw [hnat]; simp [ho]
        · rw [hnat]; simp [hb]
        · rw [hnat]; simp [hf4]
        · rw [hnat]; simp [hf5]
        · rw [hnat]; simp [hf2]
        · rw [hnat]; simp [hf6]
        · rw [hreal]; exact hrz
        · rw [hreal]; exact ht0
        · rw [hreal]; exact ht1
        · rw [hreal]; exact ht2
        · rw [hnat]; simp
        · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_neg (by decide), if_pos rfl, hnat, if_pos rfl]; ring
        · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_pos rfl, hnat, if_pos rfl]; ring
        · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_pos rfl, hnat, if_pos rfl]; ring
        · rw [hnat, if_neg (by decide), if_neg (by decide), if_pos rfl, hnat, if_pos rfl]; ring
        · rw [hnat, if_neg (by decide), if_pos rfl, hnat, if_pos rfl]; ring
        · intro _
          rw [hnat, if_pos rfl, Nat.add_sub_cancel]
          omega
        · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
          have hpos_d : 1 ≤ 3 * m ^ 2 + 3 * m + 1 := by omega
          omega)
      hpc₁ hInv₁
    have hbound_w : (k - (memOf s₁).natReg fCb) * (6 + 2) + 1 ≤ 8 * k + 1 := by
      have : k - (memOf s₁).natReg fCb ≤ k := Nat.sub_le _ _
      omega
    refine exec_mono (exec_seq (b₂ := 2) (exec_mono hwhile hbound_w (fun _ h => h) (fun _ h => h)) ?_)
      (by omega) (fun _ h => h) (fun _ h => h)
    intro s₂ hpc₂ ⟨hI₂, hge₂⟩
    rcases hI₂ with ⟨hk, hn, hz, ho, hb, hf4, hf5, _, _, hrz, ht0, ht1, ht2,
      hm1, hsx, hcb, _, _, _, hprev⟩
    have hm_eq : (memOf s₂).natReg fM = cubeCeil k :=
      eq_cubeCeil hm1 (by rw [hk, hcb] at hge₂; exact hge₂) hprev
    refine exec_block (by rfl) hemb3 hpc₂ ?_
    have h1 : instrMem k v target (.natAdd fFourM fM fM) (memOf s₂) =
        (memOf s₂).putNat fFourM (cubeCeil k + cubeCeil k) := by simp only [instrMem, hm_eq]
    have h2 : instrMem k v target (.natAdd fFourM fFourM fFourM)
        ((memOf s₂).putNat fFourM (cubeCeil k + cubeCeil k)) =
        ((memOf s₂).putNat fFourM (cubeCeil k + cubeCeil k)).putNat
          fFourM (cubeCeil k + cubeCeil k + (cubeCeil k + cubeCeil k)) := by
      simp only [instrMem, Mem.putNat, Function.update_self]
    have hnat : ∀ x, (execBlock k v target
        [.natAdd fFourM fM fM, .natAdd fFourM fFourM fFourM] (memOf s₂)).natReg x =
        if x = fFourM then 4 * cubeCeil k else (memOf s₂).natReg x := by
      intro x
      simp only [execBlock, h1, h2]
      simp only [Mem.putNat, Function.update_apply]
      by_cases hx : x = fFourM <;> simp only [hx, ↓reduceIte]
      ring
    have hreal : (execBlock k v target
        [.natAdd fFourM fM fM, .natAdd fFourM fFourM fFourM] (memOf s₂)).realReg =
        (memOf s₂).realReg := by
      simp only [execBlock, h1, h2]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnat]; simp [hk]
    · rw [hnat]; simp [hn]
    · rw [hnat]; simp [hz]
    · rw [hnat]; simp [ho]
    · rw [hnat]; simp [hb]
    · rw [hnat]; simp [hm_eq]
    · rw [hnat]; simp [hsx, hm_eq]
    · rw [hnat]; simp [hf4]
    · rw [hnat]; simp
    · rw [hnat]; simp [hf5]
    · rw [hreal]; exact hrz
    · rw [hreal]; exact ht0
    · rw [hreal]; exact ht1
    · rw [hreal]; exact ht2

/-! ## Subprogram 2: Parameterized In-Place Selection Sort (`O((R - L)^2)` steps) -/

/-- Comparison branch used inside selection sort (`asc = true` selects min, `asc = false` selects max). -/
def progSortCmp (asc : Bool) : Prog :=
  let updateBody := Prog.block [
    .natAdd fBest fSJ rZero,
    .realAdd frBest frCur rrZero
  ]
  if asc then Prog.ifRealLT frCur frBest updateBody .empty
  else Prog.ifRealLT frBest frCur updateBody .empty

/-- Selection sort `idx[fSortL .. fSortR)` in place by `v(·)_axis`. -/
def progSortRange (axis : Fin 3) (asc : Bool) : Prog :=
  .seq (Prog.block [.natAdd fSI fSortL rZero])
  (.whileNatLT fSI fSortR (
    .seq (Prog.block [
      .natAdd fBest fSI rZero,
      .natAdd fAddr1 rBase fBest,
      .natLoad fTmp1 fAddr1,
      .readPoint frBest fTmp1 axis,
      .natAdd fSJ fSI rOne
    ])
    (.seq (.whileNatLT fSJ fSortR (
      .seq (Prog.block [
        .natAdd fAddr1 rBase fSJ,
        .natLoad fTmp1 fAddr1,
        .readPoint frCur fTmp1 axis
      ])
      (.seq (progSortCmp asc)
        (Prog.block [.natAdd fSJ fSJ rOne]))
    ))
    (Prog.block [
      .natAdd fAddr1 rBase fSI,
      .natLoad fTmp1 fAddr1,
      .natAdd fAddr2 rBase fBest,
      .natLoad fTmp2 fAddr2,
      .natStore fAddr1 fTmp2,
      .natStore fAddr2 fTmp1,
      .natAdd fSI fSI rOne
    ]))
  ))

/-- Helper: ordering relation selected by `asc : Bool`. -/
def cmpLe (asc : Bool) (x y : ℝ) : Prop :=
  if asc then x ≤ y else y ≤ x

lemma cmpLe_refl (asc : Bool) (x : ℝ) : cmpLe asc x x := by
  cases asc <;> exact le_rfl

lemma cmpLe_trans {asc : Bool} {x y z : ℝ} (h1 : cmpLe asc x y) (h2 : cmpLe asc y z) :
    cmpLe asc x z := by
  cases asc
  · simp only [cmpLe, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢; linarith
  · simp only [cmpLe, ↓reduceIte] at h1 h2 ⊢; linarith

lemma progSortRange_spec {big : List Instruction} {off k L R : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State} {H : State → Prop} (axis : Fin 3) (asc : Bool)
    (hemb : Embeds big off (progSortRange axis asc)) (hpc : s.pc = off)
    (hLR : L ≤ R) (hRk : R ≤ k)
    (hK : (memOf s).natReg rK = k) (hZ : (memOf s).natReg rZero = 0)
    (hO : (memOf s).natReg rOne = 1) (hB : (memOf s).natReg rBase = 100)
    (hRZ : (memOf s).realReg rrZero = 0)
    (hL : (memOf s).natReg fSortL = L) (hR : (memOf s).natReg fSortR = R)
    (hPerm : IsIdxPerm k (idxOf (memOf s))) :
    Exec big off (progSortRange axis asc).len k v target s
      (fun mem =>
        (∀ x < 16, mem.natReg x = (memOf s).natReg x) ∧
        (∀ x, 25 ≤ x → x < 100 → mem.natReg x = (memOf s).natReg x) ∧
        (∀ t, t < L ∨ R ≤ t → idxOf mem t = idxOf (memOf s) t) ∧
        (∀ x, x ≠ frBest → x ≠ frCur → mem.realReg x = (memOf s).realReg x) ∧
        IsIdxPerm k (idxOf mem) ∧
        (∀ t, L ≤ t → t < R → ∃ t', L ≤ t' ∧ t' < R ∧ idxOf mem t = idxOf (memOf s) t') ∧
        RangeSorted v axis asc (idxOf mem) L R)
      H (32 * (R - L) ^ 2 + 5) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let m0 := memOf s
  let Preserve : Mem → Prop := fun mem =>
    (∀ x < 16, mem.natReg x = m0.natReg x) ∧
    (∀ x, 25 ≤ x → x < 100 → mem.natReg x = m0.natReg x) ∧
    mem.natReg fSortL = L ∧ mem.natReg fSortR = R ∧
    (∀ t, t < L ∨ R ≤ t → idxOf mem t = idxOf m0 t) ∧
    (∀ x, x ≠ frBest → x ≠ frCur → mem.realReg x = m0.realReg x) ∧
    IsIdxPerm k (idxOf mem) ∧
    (∀ t, L ≤ t → t < R → ∃ t', L ≤ t' ∧ t' < R ∧ idxOf mem t = idxOf m0 t')
  let OuterInv : Mem → Prop := fun mem =>
    Preserve mem ∧ L ≤ mem.natReg fSI ∧ mem.natReg fSI ≤ R ∧
    RangeSorted v axis asc (idxOf mem) L (mem.natReg fSI) ∧
    (∀ i j, L ≤ i → i < mem.natReg fSI → mem.natReg fSI ≤ j → j < R →
      cmpLe asc (v (idxOf mem i) axis) (v (idxOf mem j) axis))
  refine exec_mono (exec_seq (b₂ := 32 * (R - L) ^ 2 + 4) (exec_block (by rfl) hemb1 hpc (Q := OuterInv) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · have hnat : ∀ x, (execBlock k v target [.natAdd fSI fSortL rZero] m0).natReg x =
        if x = fSI then L else m0.natReg x := by
      intro x; simp only [m0, execBlock, instrMem, Mem.putNat, hL, hZ, Nat.add_zero, Function.update_apply]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hnat, if_neg (by dsimp [fSI]; omega)]
    · intro x hx1 hx2; rw [hnat, if_neg (by dsimp [fSI]; omega)]
    · rw [hnat, if_neg (by decide)]; exact hL
    · rw [hnat, if_neg (by decide)]; exact hR
    · intro t _; dsimp only [idxOf]; rw [hnat, if_neg (by dsimp [fSI]; omega)]
    · intro x _ _; rfl
    · have heq : idxOf (execBlock k v target [.natAdd fSI fSortL rZero] m0) = idxOf m0 := by
        funext t; dsimp only [idxOf]; rw [hnat, if_neg (by dsimp [fSI]; omega)]
      rw [heq]; exact hPerm
    · intro t ht1 ht2; refine ⟨t, ht1, ht2, ?_⟩
      dsimp only [idxOf]; rw [hnat, if_neg (by dsimp [fSI]; omega)]
    · rw [hnat, if_pos rfl]
    · rw [hnat, if_pos rfl]; exact hLR
    · intro i j hi1 hi2 hj; rw [hnat, if_pos rfl] at hj; omega
    · intro i j hi1 hi2 _ _; rw [hnat, if_pos rfl] at hi2; omega
  · intro s₁ hpc₁ hO₁
    let bodyCost : ℕ := 10 * (R - L) + 18
    have hwhile := exec_whileNatLT_const (k := k) (v := v) (target := target) (H := H)
      (Inv := OuterInv) (M := fun mem => R - mem.natReg fSI)
      (cost := bodyCost) hemb2
      (fun s₂ hpc₂ hO₂ hlt₂ => by
        rcases hO₂ with ⟨hP₂, hLsi, hsiR, hsort₂, hpart₂⟩
        rcases hP₂ with ⟨hlow, hmid, hfL, hfR, hout, hrealP, hperm₂, hcl₂⟩
        set ci := (memOf s₂).natReg fSI
        have hci_lt : ci < R := by rw [hfR] at hlt₂; exact hlt₂
        have hk₂ : (memOf s₂).natReg rK = k := by rw [hlow rK (by decide)]; exact hK
        have hz₂ : (memOf s₂).natReg rZero = 0 := by rw [hlow rZero (by decide)]; exact hZ
        have ho₂ : (memOf s₂).natReg rOne = 1 := by rw [hlow rOne (by decide)]; exact hO
        have hb₂ : (memOf s₂).natReg rBase = 100 := by rw [hlow rBase (by decide)]; exact hB
        have hrz₂ : (memOf s₂).realReg rrZero = 0 := by rw [hrealP rrZero (by decide) (by decide)]; exact hRZ
        have hbody := embeds_whileNatLT_body hemb2
        have hb1 := embeds_seq_left hbody
        have hb23 := embeds_seq_right hbody
        have hb2 := embeds_seq_left hb23
        have hb3 := embeds_seq_right hb23
        let InnerInv : Mem → Prop := fun mem =>
          Preserve mem ∧ idxOf mem = idxOf (memOf s₂) ∧
          mem.natReg fSI = ci ∧
          ci ≤ mem.natReg fBest ∧ mem.natReg fBest < mem.natReg fSJ ∧
          ci + 1 ≤ mem.natReg fSJ ∧ mem.natReg fSJ ≤ R ∧
          mem.realReg frBest = v (idxOf (memOf s₂) (mem.natReg fBest)) axis ∧
          (∀ t, ci ≤ t → t < mem.natReg fSJ →
            cmpLe asc (v (idxOf (memOf s₂) (mem.natReg fBest)) axis)
              (v (idxOf (memOf s₂) t) axis))
        refine ⟨by omega, exec_mono
          (exec_seq (b₂ := 10 * (R - L) + 8) (exec_block (by rfl) hb1 hpc₂ (Q := InnerInv) ?_) ?_)
          (by simp only [List.length_cons, List.length_nil, bodyCost]; omega) (fun _ h => h) (fun _ h => h)⟩
        · let isPre := [Instruction.natAdd fBest fSI rZero, .natAdd fAddr1 rBase fBest,
            .natLoad fTmp1 fAddr1, .readPoint frBest fTmp1 axis, .natAdd fSJ fSI rOne]
          have hci_idx_lt : idxOf (memOf s₂) ci < k := hperm₂.1 ci (by omega)
          have h1 : instrMem k v target (.natAdd fBest fSI rZero) (memOf s₂) =
              (memOf s₂).putNat fBest ci := by simp only [instrMem, hz₂, Nat.add_zero]; rfl
          have h2 : instrMem k v target (.natAdd fAddr1 rBase fBest) ((memOf s₂).putNat fBest ci) =
              ((memOf s₂).putNat fBest ci).putNat fAddr1 (100 + ci) := by
            simp only [instrMem, Mem.putNat, Function.update_self,
              Function.update_of_ne (by decide : rBase ≠ fBest), hb₂]
          have h3 : instrMem k v target (.natLoad fTmp1 fAddr1)
              (((memOf s₂).putNat fBest ci).putNat fAddr1 (100 + ci)) =
              ((((memOf s₂).putNat fBest ci).putNat fAddr1 (100 + ci)).putNat
                fTmp1 (idxOf (memOf s₂) ci)) := by
            have hne1 : 100 + ci ≠ fAddr1 := by dsimp [fAddr1]; omega
            have hne2 : 100 + ci ≠ fBest := by dsimp [fBest]; omega
            simp only [instrMem, Mem.putNat, Function.update_self,
              Function.update_of_ne hne1, Function.update_of_ne hne2, idxOf]
          have h4 : instrMem k v target (.readPoint frBest fTmp1 axis)
              ((((memOf s₂).putNat fBest ci).putNat fAddr1 (100 + ci)).putNat
                fTmp1 (idxOf (memOf s₂) ci)) =
              (((((memOf s₂).putNat fBest ci).putNat fAddr1 (100 + ci)).putNat
                fTmp1 (idxOf (memOf s₂) ci)).putReal frBest (v (idxOf (memOf s₂) ci) axis)) := by
            simp only [instrMem, Mem.putNat, Function.update_self, if_pos hci_idx_lt]
          have h5 : instrMem k v target (.natAdd fSJ fSI rOne)
              (((((memOf s₂).putNat fBest ci).putNat fAddr1 (100 + ci)).putNat
                fTmp1 (idxOf (memOf s₂) ci)).putReal frBest (v (idxOf (memOf s₂) ci) axis)) =
              ((((((memOf s₂).putNat fBest ci).putNat fAddr1 (100 + ci)).putNat
                fTmp1 (idxOf (memOf s₂) ci)).putReal frBest (v (idxOf (memOf s₂) ci) axis)).putNat
                fSJ (ci + 1)) := by
            simp only [instrMem, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : fSI ≠ fTmp1),
              Function.update_of_ne (by decide : fSI ≠ fAddr1),
              Function.update_of_ne (by decide : fSI ≠ fBest),
              Function.update_of_ne (by decide : rOne ≠ fTmp1),
              Function.update_of_ne (by decide : rOne ≠ fAddr1),
              Function.update_of_ne (by decide : rOne ≠ fBest), ho₂]
            rfl
          have hnat : ∀ x, (execBlock k v target isPre (memOf s₂)).natReg x =
              if x = fSJ then ci + 1
              else if x = fTmp1 then idxOf (memOf s₂) ci
              else if x = fAddr1 then 100 + ci
              else if x = fBest then ci
              else (memOf s₂).natReg x := by
            intro x; simp only [isPre, execBlock, h1, h2, h3, h4, h5]
            simp only [Mem.putNat, Mem.putReal, Function.update_apply]
          have hreal : ∀ x, (execBlock k v target isPre (memOf s₂)).realReg x =
              if x = frBest then v (idxOf (memOf s₂) ci) axis else (memOf s₂).realReg x := by
            intro x; simp only [isPre, execBlock, h1, h2, h3, h4, h5]
            simp only [Mem.putNat, Mem.putReal, Function.update_apply]
          have hidx_eq : idxOf (execBlock k v target isPre (memOf s₂)) = idxOf (memOf s₂) := by
            funext t; dsimp only [idxOf]
            rw [hnat, if_neg (by dsimp [fSJ]; omega), if_neg (by dsimp [fTmp1]; omega),
              if_neg (by dsimp [fAddr1]; omega), if_neg (by dsimp [fBest]; omega)]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hidx_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx; rw [hnat, if_neg (by dsimp [fSJ]; omega), if_neg (by dsimp [fTmp1]; omega),
              if_neg (by dsimp [fAddr1]; omega), if_neg (by dsimp [fBest]; omega)]; exact hlow x hx
          · intro x hx1 hx2; rw [hnat, if_neg (by dsimp [fSJ]; omega), if_neg (by dsimp [fTmp1]; omega),
              if_neg (by dsimp [fAddr1]; omega), if_neg (by dsimp [fBest]; omega)]; exact hmid x hx1 hx2
          · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hfL
          · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hfR
          · intro t ht; rw [hidx_eq]; exact hout t ht
          · intro x hx1 hx2; rw [hreal, if_neg hx1]; exact hrealP x hx1 hx2
          · rw [hidx_eq]; exact hperm₂
          · intro t ht1 ht2; rw [hidx_eq]; exact hcl₂ t ht1 ht2
          · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
          · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
          · rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
              hnat, if_pos rfl]; omega
          · rw [hnat, if_pos rfl]
          · rw [hnat, if_pos rfl]; omega
          · rw [hreal, if_pos rfl, hnat, if_neg (by decide), if_neg (by decide),
              if_neg (by decide), if_pos rfl]
          · intro t ht1 ht2
            rw [hnat, if_pos rfl] at ht2
            rw [hnat, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
            have hteq : t = ci := by omega
            rw [hteq]; exact cmpLe_refl asc _
        · intro s₃ hpc₃ hIn₃
          have hinner := exec_whileNatLT_const (k := k) (v := v) (target := target) (H := H)
            (Inv := InnerInv) (M := fun mem => R - mem.natReg fSJ)
            (cost := 8) hb2
            (fun s₄ hpc₄ hIn₄ hlt₄ => by
              rcases hIn₄ with ⟨hP₄, hidx₄, hsi₄, hbest_ge, hbest_lt, hsj_ge, hsj_le, hrb₄, hmin₄⟩
              rcases hP₄ with ⟨hlow₄, hmid₄, hfL₄, hfR₄, hout₄, hrealP₄, hperm₄, hcl₄⟩
              set cj := (memOf s₄).natReg fSJ
              set cb := (memOf s₄).natReg fBest
              have hcj_lt : cj < R := by rw [hfR₄] at hlt₄; exact hlt₄
              have hz₄ : (memOf s₄).natReg rZero = 0 := by rw [hlow₄ rZero (by decide)]; exact hZ
              have ho₄ : (memOf s₄).natReg rOne = 1 := by rw [hlow₄ rOne (by decide)]; exact hO
              have hb₄ : (memOf s₄).natReg rBase = 100 := by rw [hlow₄ rBase (by decide)]; exact hB
              have hrz₄ : (memOf s₄).realReg rrZero = 0 := by rw [hrealP₄ rrZero (by decide) (by decide)]; exact hRZ
              have hcj_idx_lt : idxOf (memOf s₂) cj < k := hperm₂.1 cj (by omega)
              have hib := embeds_whileNatLT_body hb2
              have hib1 := embeds_seq_left hib
              have hib23 := embeds_seq_right hib
              have hib2 := embeds_seq_left hib23
              have hib3 := embeds_seq_right hib23
              refine ⟨by omega, exec_mono (exec_seq (b₂ := 5) (exec_block (by rfl) hib1 hpc₄
                (Q := fun mem => Preserve mem ∧ idxOf mem = idxOf (memOf s₂) ∧
                  mem.natReg fSI = ci ∧ mem.natReg fBest = cb ∧ mem.natReg fSJ = cj ∧
                  mem.realReg frBest = v (idxOf (memOf s₂) cb) axis ∧
                  mem.realReg frCur = v (idxOf (memOf s₂) cj) axis) ?_) ?_)
                (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)⟩
              · let isLoad := [Instruction.natAdd fAddr1 rBase fSJ, .natLoad fTmp1 fAddr1,
                  .readPoint frCur fTmp1 axis]
                have hcj_val : (memOf s₄).natReg (100 + cj) = idxOf (memOf s₂) cj := by
                  have := congrFun hidx₄ cj; exact this
                have h1 : instrMem k v target (.natAdd fAddr1 rBase fSJ) (memOf s₄) =
                    (memOf s₄).putNat fAddr1 (100 + cj) := by simp only [instrMem, hb₄]; rfl
                have h2 : instrMem k v target (.natLoad fTmp1 fAddr1)
                    ((memOf s₄).putNat fAddr1 (100 + cj)) =
                    ((memOf s₄).putNat fAddr1 (100 + cj)).putNat fTmp1 (idxOf (memOf s₂) cj) := by
                  have hne : 100 + cj ≠ fAddr1 := by dsimp [fAddr1]; omega
                  simp only [instrMem, Mem.putNat, Function.update_self,
                    Function.update_of_ne hne, hcj_val]
                have h3 : instrMem k v target (.readPoint frCur fTmp1 axis)
                    (((memOf s₄).putNat fAddr1 (100 + cj)).putNat fTmp1 (idxOf (memOf s₂) cj)) =
                    ((((memOf s₄).putNat fAddr1 (100 + cj)).putNat fTmp1 (idxOf (memOf s₂) cj)).putReal
                      frCur (v (idxOf (memOf s₂) cj) axis)) := by
                  simp only [instrMem, Mem.putNat, Function.update_self, if_pos hcj_idx_lt]
                have hnat : ∀ x, (execBlock k v target isLoad (memOf s₄)).natReg x =
                    if x = fTmp1 then idxOf (memOf s₂) cj
                    else if x = fAddr1 then 100 + cj
                    else (memOf s₄).natReg x := by
                  intro x; simp only [isLoad, execBlock, h1, h2, h3]
                  simp only [Mem.putNat, Mem.putReal, Function.update_apply]
                have hreal : ∀ x, (execBlock k v target isLoad (memOf s₄)).realReg x =
                    if x = frCur then v (idxOf (memOf s₂) cj) axis else (memOf s₄).realReg x := by
                  intro x; simp only [isLoad, execBlock, h1, h2, h3]
                  simp only [Mem.putNat, Mem.putReal, Function.update_apply]
                have hidx_eq : idxOf (execBlock k v target isLoad (memOf s₄)) = idxOf (memOf s₂) := by
                  funext t; dsimp only [idxOf]
                  rw [hnat, if_neg (by dsimp [fTmp1]; omega), if_neg (by dsimp [fAddr1]; omega)]
                  exact congrFun hidx₄ t
                refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hidx_eq, ?_, ?_, ?_, ?_, ?_⟩
                · intro x hx; rw [hnat, if_neg (by dsimp [fTmp1]; omega), if_neg (by dsimp [fAddr1]; omega)]; exact hlow₄ x hx
                · intro x hx1 hx2; rw [hnat, if_neg (by dsimp [fTmp1]; omega), if_neg (by dsimp [fAddr1]; omega)]; exact hmid₄ x hx1 hx2
                · rw [hnat, if_neg (by decide), if_neg (by decide)]; exact hfL₄
                · rw [hnat, if_neg (by decide), if_neg (by decide)]; exact hfR₄
                · intro t ht; rw [hidx_eq]; rw [← hidx₄]; exact hout₄ t ht
                · intro x hx1 hx2; rw [hreal, if_neg hx2]; exact hrealP₄ x hx1 hx2
                · rw [hidx_eq]; exact hperm₂
                · intro t ht1 ht2; rw [hidx_eq]; rw [← hidx₄]; exact hcl₄ t ht1 ht2
                · rw [hnat, if_neg (by decide), if_neg (by decide)]; exact hsi₄
                · rw [hnat, if_neg (by decide), if_neg (by decide)]
                · rw [hnat, if_neg (by decide), if_neg (by decide)]
                · rw [hreal, if_neg (by decide)]; exact hrb₄
                · rw [hreal, if_pos rfl]
              · intro s₅ hpc₅ ⟨hP₅, hidx₅, hsi₅, hcb₅, hcj₅, hrb₅, hrc₅⟩
                let PostCmp : Mem → Prop := fun mem =>
                  Preserve mem ∧ idxOf mem = idxOf (memOf s₂) ∧
                  mem.natReg fSI = ci ∧ mem.natReg fSJ = cj ∧
                  ci ≤ mem.natReg fBest ∧ mem.natReg fBest ≤ cj ∧
                  mem.realReg frBest = v (idxOf (memOf s₂) (mem.natReg fBest)) axis ∧
                  (∀ t, ci ≤ t → t ≤ cj →
                    cmpLe asc (v (idxOf (memOf s₂) (mem.natReg fBest)) axis)
                      (v (idxOf (memOf s₂) t) axis))
                refine exec_seq (Q₁ := PostCmp) (b₁ := 4) (b₂ := 1) ?_ ?_
                · have hupd : ∀ (s₆ : State) (offU : ℕ),
                      Embeds big offU (Prog.block [.natAdd fBest fSJ rZero, .realAdd frBest frCur rrZero]) →
                      s₆.pc = offU → memOf s₆ = memOf s₅ →
                      cmpLe asc (v (idxOf (memOf s₂) cj) axis) (v (idxOf (memOf s₂) cb) axis) →
                      Exec big offU 2 k v target s₆ PostCmp H 2 := by
                    intro s₆ offU hembU hpcU hmU hle_new
                    refine exec_block (by rfl) hembU hpcU ?_
                    rw [hmU]
                    rcases hP₅ with ⟨hlow₅, hmid₅, hfL₅, hfR₅, hout₅, hrealP₅, hperm₅, hcl₅⟩
                    have hz₅ : (memOf s₅).natReg rZero = 0 := by rw [hlow₅ rZero (by decide)]; exact hZ
                    have hrz₅ : (memOf s₅).realReg rrZero = 0 := by rw [hrealP₅ rrZero (by decide) (by decide)]; exact hRZ
                    have h1 : instrMem k v target (.natAdd fBest fSJ rZero) (memOf s₅) =
                        (memOf s₅).putNat fBest cj := by simp only [instrMem, hcj₅, hz₅, Nat.add_zero]
                    have h2 : instrMem k v target (.realAdd frBest frCur rrZero)
                        ((memOf s₅).putNat fBest cj) =
                        ((memOf s₅).putNat fBest cj).putReal frBest (v (idxOf (memOf s₂) cj) axis) := by
                      simp only [instrMem, Mem.putNat, hrc₅, hrz₅, add_zero]
                    have hnat : ∀ x, (execBlock k v target
                        [.natAdd fBest fSJ rZero, .realAdd frBest frCur rrZero] (memOf s₅)).natReg x =
                        if x = fBest then cj else (memOf s₅).natReg x := by
                      intro x; simp only [execBlock, h1, h2]
                      simp only [Mem.putNat, Mem.putReal, Function.update_apply]
                    have hreal : ∀ x, (execBlock k v target
                        [.natAdd fBest fSJ rZero, .realAdd frBest frCur rrZero] (memOf s₅)).realReg x =
                        if x = frBest then v (idxOf (memOf s₂) cj) axis else (memOf s₅).realReg x := by
                      intro x; simp only [execBlock, h1, h2]
                      simp only [Mem.putNat, Mem.putReal, Function.update_apply]
                    have hidx_eq : idxOf (execBlock k v target
                        [.natAdd fBest fSJ rZero, .realAdd frBest frCur rrZero] (memOf s₅)) = idxOf (memOf s₂) := by
                      funext t; dsimp only [idxOf]; rw [hnat, if_neg (by dsimp [fBest]; omega)]
                      exact congrFun hidx₅ t
                    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hidx_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro x hx; rw [hnat, if_neg (by dsimp [fBest]; omega)]; exact hlow₅ x hx
                    · intro x hx1 hx2; rw [hnat, if_neg (by dsimp [fBest]; omega)]; exact hmid₅ x hx1 hx2
                    · rw [hnat, if_neg (by decide)]; exact hfL₅
                    · rw [hnat, if_neg (by decide)]; exact hfR₅
                    · intro t ht; rw [hidx_eq, ← hidx₅]; exact hout₅ t ht
                    · intro x hx1 hx2; rw [hreal, if_neg hx1]; exact hrealP₅ x hx1 hx2
                    · rw [hidx_eq]; exact hperm₂
                    · intro t ht1 ht2; rw [hidx_eq, ← hidx₅]; exact hcl₅ t ht1 ht2
                    · rw [hnat, if_neg (by decide)]; exact hsi₅
                    · rw [hnat, if_neg (by decide)]; exact hcj₅
                    · rw [hnat, if_pos rfl]; omega
                    · rw [hnat, if_pos rfl]
                    · rw [hreal, if_pos rfl, hnat, if_pos rfl]
                    · intro t ht1 ht2
                      rw [hnat, if_pos rfl]
                      by_cases hteq : t = cj
                      · rw [hteq]; exact cmpLe_refl asc _
                      · exact cmpLe_trans hle_new (hmin₄ t ht1 (by omega))
                  have hkeep : ∀ (s₆ : State) (offE : ℕ), s₆.pc = offE → memOf s₆ = memOf s₅ →
                      cmpLe asc (v (idxOf (memOf s₂) cb) axis) (v (idxOf (memOf s₂) cj) axis) →
                      Exec big offE 0 k v target s₆ PostCmp H 0 := by
                    intro s₆ offE hpcE hmE hle_old
                    refine exec_empty hpcE ?_
                    rw [hmE]
                    refine ⟨hP₅, hidx₅, hsi₅, hcj₅, by rw [hcb₅]; exact hbest_ge,
                      by rw [hcb₅]; omega, by rw [hcb₅]; exact hrb₅, ?_⟩
                    intro t ht1 ht2
                    rw [hcb₅]
                    by_cases hteq : t = cj
                    · rw [hteq]; exact hle_old
                    · exact hmin₄ t ht1 (by omega)
                  cases asc
                  · dsimp only [progSortCmp, Bool.false_eq_true, ↓reduceIte] at hib2 ⊢
                    refine exec_mono (exec_ifRealLT hib2 hpc₅ (bThen := 2) (bElse := 0) ?_ ?_)
                      (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h)
                    · intro hlt_r s₆ hpc₆ hm₆
                      rw [hrb₅, hrc₅] at hlt_r
                      exact hupd s₆ _ (embeds_ifRealLE_else hib2) hpc₆ hm₆
                        (by simp only [cmpLe, Bool.false_eq_true, ↓reduceIte]; linarith)
                    · intro hge_r s₆ hpc₆ hm₆
                      rw [hrb₅, hrc₅] at hge_r
                      exact hkeep s₆ _ hpc₆ hm₆
                        (by simp only [cmpLe, Bool.false_eq_true, ↓reduceIte]; linarith)
                  · dsimp only [progSortCmp, ↓reduceIte] at hib2 ⊢
                    refine exec_mono (exec_ifRealLT hib2 hpc₅ (bThen := 2) (bElse := 0) ?_ ?_)
                      (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h)
                    · intro hlt_r s₆ hpc₆ hm₆
                      rw [hrb₅, hrc₅] at hlt_r
                      exact hupd s₆ _ (embeds_ifRealLE_else hib2) hpc₆ hm₆
                        (by simp only [cmpLe, ↓reduceIte]; linarith)
                    · intro hge_r s₆ hpc₆ hm₆
                      rw [hrb₅, hrc₅] at hge_r
                      exact hkeep s₆ _ hpc₆ hm₆
                        (by simp only [cmpLe, ↓reduceIte]; linarith)
                · intro s₆ hpc₆ ⟨hP₆, hidx₆, hsi₆, hcj₆, hb_ge₆, hb_le₆, hrb₆, hmin₆⟩
                  refine exec_block (by rfl) hib3 hpc₆ ?_
                  rcases hP₆ with ⟨hlow₆, hmid₆, hfL₆, hfR₆, hout₆, hrealP₆, hperm₆, hcl₆⟩
                  have ho₆ : (memOf s₆).natReg rOne = 1 := by rw [hlow₆ rOne (by decide)]; exact hO
                  have hnat : ∀ x, (execBlock k v target [.natAdd fSJ fSJ rOne] (memOf s₆)).natReg x =
                      if x = fSJ then cj + 1 else (memOf s₆).natReg x := by
                    intro x; simp only [execBlock, instrMem, Mem.putNat, hcj₆, ho₆, Function.update_apply]
                  have hidx_eq : idxOf (execBlock k v target [.natAdd fSJ fSJ rOne] (memOf s₆)) =
                      idxOf (memOf s₂) := by
                    funext t; dsimp only [idxOf]; rw [hnat, if_neg (by dsimp [fSJ]; omega)]
                    exact congrFun hidx₆ t
                  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hidx_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
                  · intro x hx; rw [hnat, if_neg (by dsimp [fSJ]; omega)]; exact hlow₆ x hx
                  · intro x hx1 hx2; rw [hnat, if_neg (by dsimp [fSJ]; omega)]; exact hmid₆ x hx1 hx2
                  · rw [hnat, if_neg (by decide)]; exact hfL₆
                  · rw [hnat, if_neg (by decide)]; exact hfR₆
                  · intro t ht; rw [hidx_eq, ← hidx₆]; exact hout₆ t ht
                  · intro x hx1 hx2; exact hrealP₆ x hx1 hx2
                  · rw [hidx_eq]; exact hperm₂
                  · intro t ht1 ht2; rw [hidx_eq, ← hidx₆]; exact hcl₆ t ht1 ht2
                  · rw [hnat, if_neg (by decide)]; exact hsi₆
                  · rw [hnat, if_neg (by decide)]; exact hb_ge₆
                  · rw [hnat, if_neg (by decide), hnat, if_pos rfl]; omega
                  · rw [hnat, if_pos rfl]; omega
                  · rw [hnat, if_pos rfl]; omega
                  · rw [hnat, if_neg (by decide)]; exact hrb₆
                  · intro t ht1 ht2
                    rw [hnat, if_pos rfl] at ht2
                    rw [hnat, if_neg (by decide)]
                    exact hmin₆ t ht1 (by omega)
                  · rw [hnat, if_pos rfl]; omega)
            hpc₃ hIn₃
          have hinner_b : (R - (memOf s₃).natReg fSJ) * (8 + 2) + 1 ≤ 10 * (R - L) + 1 := by
            have := hIn₃.2.2.2.2.2.1
            have : R - (memOf s₃).natReg fSJ ≤ R - L := by omega
            omega
          refine exec_seq (b₁ := 10 * (R - L) + 1) (b₂ := 7)
            (exec_mono hinner hinner_b (fun _ h => h) (fun _ h => h)) ?_
          intro s₄ hpc₄ ⟨hIn₄, hge₄⟩
          rcases hIn₄ with ⟨hP₄, hidx₄, hsi₄, hbest_ge, hbest_lt, hsj_ge, hsj_le, _, hmin₄⟩
          rcases hP₄ with ⟨hlow₄, hmid₄, hfL₄, hfR₄, hout₄, hrealP₄, hperm₄, hcl₄⟩
          have hsj_eq : (memOf s₄).natReg fSJ = R := by rw [hfR₄] at hge₄; omega
          set cb := (memOf s₄).natReg fBest
          have hcb_lt : cb < R := by omega
          have ho₄ : (memOf s₄).natReg rOne = 1 := by rw [hlow₄ rOne (by decide)]; exact hO
          have hb₄ : (memOf s₄).natReg rBase = 100 := by rw [hlow₄ rBase (by decide)]; exact hB
          refine exec_block (by rfl) hb3 hpc₄ ?_
          let isSwap := [Instruction.natAdd fAddr1 rBase fSI, .natLoad fTmp1 fAddr1,
            .natAdd fAddr2 rBase fBest, .natLoad fTmp2 fAddr2,
            .natStore fAddr1 fTmp2, .natStore fAddr2 fTmp1, .natAdd fSI fSI rOne]
          set vi := idxOf (memOf s₂) ci
          set vb := idxOf (memOf s₂) cb
          have hvi : (memOf s₄).natReg (100 + ci) = vi := congrFun hidx₄ ci
          have hvb : (memOf s₄).natReg (100 + cb) = vb := congrFun hidx₄ cb
          have h1 : instrMem k v target (.natAdd fAddr1 rBase fSI) (memOf s₄) =
              (memOf s₄).putNat fAddr1 (100 + ci) := by simp only [instrMem, hb₄, hsi₄]
          have h2 : instrMem k v target (.natLoad fTmp1 fAddr1) ((memOf s₄).putNat fAddr1 (100 + ci)) =
              ((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi := by
            have hne : 100 + ci ≠ fAddr1 := by dsimp [fAddr1]; omega
            simp only [instrMem, Mem.putNat, Function.update_self, Function.update_of_ne hne, hvi]
          have h3 : instrMem k v target (.natAdd fAddr2 rBase fBest)
              (((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi) =
              ((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)) := by
            simp only [instrMem, Mem.putNat,
              Function.update_of_ne (by decide : rBase ≠ fTmp1),
              Function.update_of_ne (by decide : rBase ≠ fAddr1),
              Function.update_of_ne (by decide : fBest ≠ fTmp1),
              Function.update_of_ne (by decide : fBest ≠ fAddr1), hb₄]
            rfl
          have h4 : instrMem k v target (.natLoad fTmp2 fAddr2)
              ((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)) =
              (((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)).putNat
                fTmp2 vb) := by
            have hne1 : 100 + cb ≠ fAddr2 := by dsimp [fAddr2]; omega
            have hne2 : 100 + cb ≠ fTmp1 := by dsimp [fTmp1]; omega
            have hne3 : 100 + cb ≠ fAddr1 := by dsimp [fAddr1]; omega
            simp only [instrMem, Mem.putNat, Function.update_self,
              Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3, hvb]
          have h5 : instrMem k v target (.natStore fAddr1 fTmp2)
              (((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)).putNat
                fTmp2 vb) =
              ((((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)).putNat
                fTmp2 vb).putNat (100 + ci) vb) := by
            simp only [instrMem, Mem.putNat, Function.update_self,
              Function.update_of_ne (by decide : fAddr1 ≠ fTmp2),
              Function.update_of_ne (by decide : fAddr1 ≠ fAddr2),
              Function.update_of_ne (by decide : fAddr1 ≠ fTmp1)]
          have h6 : instrMem k v target (.natStore fAddr2 fTmp1)
              ((((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)).putNat
                fTmp2 vb).putNat (100 + ci) vb) =
              (((((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)).putNat
                fTmp2 vb).putNat (100 + ci) vb).putNat (100 + cb) vi) := by
            have hne1 : fAddr2 ≠ 100 + ci := by dsimp [fAddr2]; omega
            have hne2 : fTmp1 ≠ 100 + ci := by dsimp [fTmp1]; omega
            simp only [instrMem, Mem.putNat, Function.update_self,
              Function.update_of_ne hne1, Function.update_of_ne hne2,
              Function.update_of_ne (by decide : fAddr2 ≠ fTmp2),
              Function.update_of_ne (by decide : fTmp1 ≠ fTmp2),
              Function.update_of_ne (by decide : fTmp1 ≠ fAddr2)]
          have h7 : instrMem k v target (.natAdd fSI fSI rOne)
              (((((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)).putNat
                fTmp2 vb).putNat (100 + ci) vb).putNat (100 + cb) vi) =
              ((((((((memOf s₄).putNat fAddr1 (100 + ci)).putNat fTmp1 vi).putNat fAddr2 (100 + cb)).putNat
                fTmp2 vb).putNat (100 + ci) vb).putNat (100 + cb) vi).putNat fSI (ci + 1)) := by
            have hne1 : fSI ≠ 100 + cb := by dsimp [fSI]; omega
            have hne2 : fSI ≠ 100 + ci := by dsimp [fSI]; omega
            have hne3 : rOne ≠ 100 + cb := by dsimp [rOne]; omega
            have hne4 : rOne ≠ 100 + ci := by dsimp [rOne]; omega
            simp only [instrMem, Mem.putNat,
              Function.update_of_ne hne1, Function.update_of_ne hne2,
              Function.update_of_ne hne3, Function.update_of_ne hne4,
              Function.update_of_ne (by decide : fSI ≠ fTmp2),
              Function.update_of_ne (by decide : fSI ≠ fAddr2),
              Function.update_of_ne (by decide : fSI ≠ fTmp1),
              Function.update_of_ne (by decide : fSI ≠ fAddr1),
              Function.update_of_ne (by decide : rOne ≠ fTmp2),
              Function.update_of_ne (by decide : rOne ≠ fAddr2),
              Function.update_of_ne (by decide : rOne ≠ fTmp1),
              Function.update_of_ne (by decide : rOne ≠ fAddr1), hsi₄, ho₄]
          let mNew := execBlock k v target isSwap (memOf s₄)
          have hnat : ∀ x, mNew.natReg x =
              if x = fSI then ci + 1
              else if x = 100 + cb then vi
              else if x = 100 + ci then vb
              else if x = fTmp2 then vb
              else if x = fAddr2 then 100 + cb
              else if x = fTmp1 then vi
              else if x = fAddr1 then 100 + ci
              else (memOf s₄).natReg x := by
            intro x; simp only [mNew, isSwap, execBlock, h1, h2, h3, h4, h5, h6, h7]
            simp only [Mem.putNat, Function.update_apply]
          have hreal : mNew.realReg = (memOf s₄).realReg := by
            simp only [mNew, isSwap, execBlock, h1, h2, h3, h4, h5, h6, h7]; rfl
          have hidx_new : ∀ t, idxOf mNew t =
              if t = ci then vb else if t = cb then vi else idxOf (memOf s₂) t := by
            intro t
            dsimp only [idxOf]
            rw [hnat, if_neg (by dsimp [fSI]; omega)]
            by_cases htcb : t = cb
            · rw [htcb]
              by_cases htc : cb = ci
              · rw [if_pos rfl, if_pos htc]; simp only [vi, vb, htc]
              · rw [if_pos rfl, if_neg htc, if_pos rfl]
            · rw [if_neg (by omega)]
              by_cases htci : t = ci
              · rw [if_pos (by omega), if_pos htci]
              · rw [if_neg (by omega), if_neg (by dsimp [fTmp2]; omega),
                  if_neg (by dsimp [fAddr2]; omega), if_neg (by dsimp [fTmp1]; omega),
                  if_neg (by dsimp [fAddr1]; omega), if_neg htci, if_neg htcb]
                exact congrFun hidx₄ t
          have hperm_new : IsIdxPerm k (idxOf mNew) := by
            have heq : idxOf mNew = (fun t => if t = ci then idxOf (memOf s₂) cb
                else if t = cb then idxOf (memOf s₂) ci else idxOf (memOf s₂) t) :=
              funext hidx_new
            rw [heq]
            exact isIdxPerm_swap hperm₂ (by omega) (by omega)
          have hsi_new : mNew.natReg fSI = ci + 1 := by rw [hnat, if_pos rfl]
          refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hperm_new, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro x hx
            rw [hnat, if_neg (by dsimp [fSI]; omega), if_neg (by omega), if_neg (by omega),
              if_neg (by dsimp [fTmp2]; omega), if_neg (by dsimp [fAddr2]; omega),
              if_neg (by dsimp [fTmp1]; omega), if_neg (by dsimp [fAddr1]; omega)]
            exact hlow₄ x hx
          · intro x hx1 hx2
            rw [hnat, if_neg (by dsimp [fSI]; omega), if_neg (by omega), if_neg (by omega),
              if_neg (by dsimp [fTmp2]; omega), if_neg (by dsimp [fAddr2]; omega),
              if_neg (by dsimp [fTmp1]; omega), if_neg (by dsimp [fAddr1]; omega)]
            exact hmid₄ x hx1 hx2
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [fSortL]; omega),
              if_neg (by dsimp [fSortL]; omega), if_neg (by decide), if_neg (by decide),
              if_neg (by decide), if_neg (by decide)]; exact hfL₄
          · rw [hnat, if_neg (by decide), if_neg (by dsimp [fSortR]; omega),
              if_neg (by dsimp [fSortR]; omega), if_neg (by decide), if_neg (by decide),
              if_neg (by decide), if_neg (by decide)]; exact hfR₄
          · intro t ht
            rw [hidx_new, if_neg (by omega), if_neg (by omega), ← hidx₄]
            exact hout₄ t ht
          · intro x hx1 hx2; rw [hreal]; exact hrealP₄ x hx1 hx2
          · intro t ht1 ht2
            rw [hidx_new]
            split_ifs
            · exact hcl₂ cb (by omega) (by omega)
            · exact hcl₂ ci (by omega) (by omega)
            · exact hcl₂ t ht1 ht2
          · rw [hsi_new]; omega
          · rw [hsi_new]; omega
          · intro a b ha hab hb_lt
            rw [hsi_new] at hb_lt
            have hcmp_ab : cmpLe asc (v (idxOf mNew a) axis) (v (idxOf mNew b) axis) := by
              by_cases hbeq : b = ci
              · subst hbeq
                by_cases haeq : a = ci
                · subst haeq; exact cmpLe_refl asc _
                · rw [hidx_new a, if_neg haeq, if_neg (by omega), hidx_new ci, if_pos rfl]
                  exact hpart₂ a cb ha (by omega) hbest_ge hcb_lt
              · rw [hidx_new a, if_neg (by omega), if_neg (by omega),
                  hidx_new b, if_neg (by omega), if_neg (by omega)]
                exact hsort₂ a b ha hab (by omega)
            exact hcmp_ab
          · intro a b ha hab_lt hba hbR
            rw [hsi_new] at hab_lt hba
            have hb_orig : ∃ t, ci ≤ t ∧ t < R ∧ idxOf mNew b = idxOf (memOf s₂) t := by
              rw [hidx_new b, if_neg (by omega)]
              by_cases hbeq : b = cb
              · rw [if_pos hbeq]; exact ⟨ci, le_rfl, hci_lt, rfl⟩
              · rw [if_neg hbeq]; exact ⟨b, by omega, hbR, rfl⟩
            rcases hb_orig with ⟨t, ht1, ht2, hbt⟩
            rw [hbt]
            by_cases haeq : a = ci
            · subst haeq
              rw [hidx_new ci, if_pos rfl]
              exact hmin₄ t ht1 (by omega)
            · rw [hidx_new a, if_neg haeq, if_neg (by omega)]
              exact hpart₂ a t ha (by omega) ht1 ht2
          · rw [hsi_new]; omega)
      hpc₁ hO₁
    have hbound : (R - (memOf s₁).natReg fSI) * (bodyCost + 2) + 1 ≤ 32 * (R - L) ^ 2 + 4 := by
      have hsi_ge : L ≤ (memOf s₁).natReg fSI := hO₁.2.1
      have hdiff : R - (memOf s₁).natReg fSI ≤ R - L := by omega
      have hlin : R - L ≤ (R - L) ^ 2 := by nlinarith
      have hmul : (R - (memOf s₁).natReg fSI) * (10 * (R - L) + 20) ≤
          (R - L) * (10 * (R - L) + 20) := Nat.mul_le_mul_right _ hdiff
      dsimp only [bodyCost]
      nlinarith
    refine exec_mono hwhile hbound ?_ (fun _ h => h)
    intro mem ⟨⟨⟨hlow, hmid, _, hfR, hout, hrealP, hperm, hcl⟩, _, hsiR, hsort, _⟩, hge⟩
    have hsi_eq : mem.natReg fSI = R := by rw [hfR] at hge; omega
    rw [hsi_eq] at hsort
    exact ⟨hlow, hmid, hout, hrealP, hperm, hcl, hsort⟩

/-! ## Shared Helpers: Quadratic Drop & `min(a + b, cap)` -/

lemma sq_sub_drop {A B : ℕ} (h2 : B ≤ A) :
    (A - B) ^ 2 + B ^ 2 ≤ A ^ 2 := by
  have h : A = (A - B) + B := (Nat.sub_add_cancel h2).symm
  calc (A - B) ^ 2 + B ^ 2
      ≤ (A - B) ^ 2 + 2 * (A - B) * B + B ^ 2 := by omega
    _ = ((A - B) + B) ^ 2 := by ring
    _ = A ^ 2 := by rw [← h]

/-- Compute `dst := min(a + b, cap)` in at most 3 steps, touching only `natReg dst`. -/
def progAddMin (dst a b cap : ℕ) : Prog :=
  .seq (Prog.block [.natAdd dst a b])
    (Prog.ifNatLT cap dst (Prog.block [.natAdd dst cap rZero]) .empty)

lemma progAddMin_spec {big : List Instruction} {off dst a b cap k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off (progAddMin dst a b cap)) (hpc : s.pc = off)
    (hne_cap : cap ≠ dst) (hne_zero : rZero ≠ dst)
    (hZ : (memOf s).natReg rZero = 0) :
    Exec big off (progAddMin dst a b cap).len k v target s
      (fun mem => mem = (memOf s).putNat dst (min ((memOf s).natReg a + (memOf s).natReg b) ((memOf s).natReg cap)))
      H 3 := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  set sumv := (memOf s).natReg a + (memOf s).natReg b
  set capv := (memOf s).natReg cap
  refine exec_mono (exec_seq (b₂ := 2) (exec_block (by rfl) hemb1 hpc
    (Q := fun mem => mem = (memOf s).putNat dst sumv)
    (by simp only [execBlock, instrMem]; rfl)) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  intro s₁ hpc₁ hm₁
  refine exec_mono (exec_ifNatLT hemb2 hpc₁ (bThen := 1) (bElse := 0) ?_ ?_)
    (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h)
  · intro hlt s₂ hpc₂ hm₂
    have hlt' : capv < sumv := by
      rw [hm₁] at hlt
      simp only [Mem.putNat, Function.update_self, Function.update_of_ne hne_cap] at hlt
      exact hlt
    refine exec_block (by rfl) (embeds_ifNatLE_else hemb2) hpc₂ ?_
    rw [hm₂, hm₁]
    simp only [execBlock, instrMem, Mem.putNat,
      Function.update_of_ne hne_cap, Function.update_of_ne hne_zero, hZ, Nat.add_zero]
    rw [Function.update_idem, Nat.min_eq_right (le_of_lt hlt')]
  · intro hge s₂ hpc₂ hm₂
    have hle' : sumv ≤ capv := by
      rw [hm₁] at hge
      simp only [Mem.putNat, Function.update_self, Function.update_of_ne hne_cap] at hge
      exact hge
    refine exec_empty hpc₂ ?_
    rw [hm₂, hm₁, Nat.min_eq_left hle']

/-- Extract `FiveBase` preservation from low natReg and realReg preservation. -/
lemma fiveBase_of_pres {k : ℕ} {target : Vector} {m1 m2 : Mem}
    (hB : FiveBase k target m1)
    (hlow : ∀ x < 16, m2.natReg x = m1.natReg x)
    (hreal : ∀ x, x ≠ frBest → x ≠ frCur → m2.realReg x = m1.realReg x) :
    FiveBase k target m2 := by
  rcases hB with ⟨hk, hn, hz, ho, hb, hm, hsx, hf4, h4m, hf5, hrz, ht0, ht1, ht2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlow rK (by decide)]; exact hk
  · rw [hlow rN (by decide)]; exact hn
  · rw [hlow rZero (by decide)]; exact hz
  · rw [hlow rOne (by decide)]; exact ho
  · rw [hlow rBase (by decide)]; exact hb
  · rw [hlow fM (by decide)]; exact hm
  · rw [hlow fSX (by decide)]; exact hsx
  · rw [hlow fFour (by decide)]; exact hf4
  · rw [hlow fFourM (by decide)]; exact h4m
  · rw [hlow fFive (by decide)]; exact hf5
  · rw [hreal rrZero (by decide) (by decide)]; exact hrz
  · rw [hreal frT0 (by decide) (by decide)]; exact ht0
  · rw [hreal frT1 (by decide) (by decide)]; exact ht1
  · rw [hreal frT2 (by decide) (by decide)]; exact ht2

/-! ## Subprogram 3: Initialize `idx[0..k-1] = 0..k-1` (`O(k)` steps) -/

def progInitIdx : Prog :=
  .seq (Prog.block [.natConst fSI 0])
  (.whileNatLT fSI rK (Prog.block [
    .natAdd fAddr1 rBase fSI,
    .natStore fAddr1 fSI,
    .natAdd fSI fSI rOne
  ]))

lemma progInitIdx_spec {big : List Instruction} {off k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off progInitIdx) (hpc : s.pc = off)
    (hBase : FiveBase k target (memOf s)) :
    Exec big off progInitIdx.len k v target s
      (fun mem => FiveBase k target mem ∧ IsIdxPerm k (idxOf mem)) H (5 * k + 5) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let LoopInv : Mem → Prop := fun mem =>
    FiveBase k target mem ∧ mem.natReg fSI ≤ k ∧
    ∀ t < mem.natReg fSI, idxOf mem t = t
  refine exec_mono (exec_seq (b₂ := 5 * k + 1) (exec_block (by rfl) hemb1 hpc (Q := LoopInv) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · rcases hBase with ⟨hk, hn, hz, ho, hb, hm, hsx, hf4, h4m, hf5, hrz, ht0, ht1, ht2⟩
    have hnat : ∀ x, (execBlock k v target [.natConst fSI 0] (memOf s)).natReg x =
        if x = fSI then 0 else (memOf s).natReg x := by
      intro x; simp only [execBlock, instrMem, Mem.putNat, Function.update_apply]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrz, ht0, ht1, ht2⟩, ?_, ?_⟩
    · rw [hnat]; simp [hk]
    · rw [hnat]; simp [hn]
    · rw [hnat]; simp [hz]
    · rw [hnat]; simp [ho]
    · rw [hnat]; simp [hb]
    · rw [hnat]; simp [hm]
    · rw [hnat]; simp [hsx]
    · rw [hnat]; simp [hf4]
    · rw [hnat]; simp [h4m]
    · rw [hnat]; simp [hf5]
    · rw [hnat]; simp
    · intro t ht; rw [hnat] at ht; simp at ht
  · intro s₁ hpc₁ hI₁
    have hwhile := exec_whileNatLT_const (k := k) (v := v) (target := target) (H := H)
      (Inv := LoopInv) (M := fun mem => k - mem.natReg fSI) (cost := 3) hemb2
      (fun s₂ hpc₂ hI₂ hlt₂ => by
        rcases hI₂ with ⟨⟨hk, hn, hz, ho, hb, hm, hsx, hf4, h4m, hf5, hrz, ht0, ht1, ht2⟩, hle, hfill⟩
        set ci := (memOf s₂).natReg fSI
        have hci_lt : ci < k := by rw [hk] at hlt₂; exact hlt₂
        refine ⟨by omega, exec_block (by rfl) (embeds_whileNatLT_body hemb2) hpc₂ ?_⟩
        let isB := [Instruction.natAdd fAddr1 rBase fSI, .natStore fAddr1 fSI, .natAdd fSI fSI rOne]
        have h1 : instrMem k v target (.natAdd fAddr1 rBase fSI) (memOf s₂) =
            (memOf s₂).putNat fAddr1 (100 + ci) := by simp only [instrMem, hb]; rfl
        have h2 : instrMem k v target (.natStore fAddr1 fSI)
            ((memOf s₂).putNat fAddr1 (100 + ci)) =
            ((memOf s₂).putNat fAddr1 (100 + ci)).putNat (100 + ci) ci := by
          simp only [instrMem, Mem.putNat, Function.update_self,
            Function.update_of_ne (by decide : fSI ≠ fAddr1)]; rfl
        have h3 : instrMem k v target (.natAdd fSI fSI rOne)
            (((memOf s₂).putNat fAddr1 (100 + ci)).putNat (100 + ci) ci) =
            ((((memOf s₂).putNat fAddr1 (100 + ci)).putNat (100 + ci) ci).putNat fSI (ci + 1)) := by
          have hne1 : fSI ≠ 100 + ci := by dsimp [fSI]; omega
          have hne2 : rOne ≠ 100 + ci := by dsimp [rOne]; omega
          simp only [instrMem, Mem.putNat, Function.update_of_ne hne1, Function.update_of_ne hne2,
            Function.update_of_ne (by decide : fSI ≠ fAddr1),
            Function.update_of_ne (by decide : rOne ≠ fAddr1), ho]; rfl
        have hnat : ∀ x, (execBlock k v target isB (memOf s₂)).natReg x =
            if x = fSI then ci + 1
            else if x = 100 + ci then ci
            else if x = fAddr1 then 100 + ci
            else (memOf s₂).natReg x := by
          intro x; simp only [isB, execBlock, h1, h2, h3]
          simp only [Mem.putNat, Function.update_apply]
        have hreal : (execBlock k v target isB (memOf s₂)).realReg = (memOf s₂).realReg := by
          simp only [isB, execBlock, h1, h2, h3]; rfl
        refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [rK]; omega), if_neg (by decide)]; exact hk
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [rN]; omega), if_neg (by decide)]; exact hn
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [rZero]; omega), if_neg (by decide)]; exact hz
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [rOne]; omega), if_neg (by decide)]; exact ho
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [rBase]; omega), if_neg (by decide)]; exact hb
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [fM]; omega), if_neg (by decide)]; exact hm
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [fSX]; omega), if_neg (by decide)]; exact hsx
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [fFour]; omega), if_neg (by decide)]; exact hf4
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [fFourM]; omega), if_neg (by decide)]; exact h4m
        · rw [hnat, if_neg (by decide), if_neg (by dsimp [fFive]; omega), if_neg (by decide)]; exact hf5
        · rw [hreal]; exact hrz
        · rw [hreal]; exact ht0
        · rw [hreal]; exact ht1
        · rw [hreal]; exact ht2
        · rw [hnat, if_pos rfl]; omega
        · intro t ht
          rw [hnat, if_pos rfl] at ht
          dsimp only [idxOf]
          rw [hnat, if_neg (by dsimp [fSI]; omega)]
          by_cases hteq : t = ci
          · rw [if_pos (by omega), hteq]
          · rw [if_neg (by omega), if_neg (by dsimp [fAddr1]; omega)]
            exact hfill t (by omega)
        · rw [hnat, if_pos rfl]; omega)
      hpc₁ hI₁
    refine exec_mono hwhile (by have : k - (memOf s₁).natReg fSI ≤ k := Nat.sub_le _ _; omega) ?_ (fun _ h => h)
    intro mem ⟨⟨hB, hle, hfill⟩, hge⟩
    have hsi_eq : mem.natReg fSI = k := by have := hB.1; omega
    refine ⟨hB, ?_, ?_⟩
    · intro i hi; rw [hfill i (by omega)]; exact hi
    · intro i hi j hj hij; rw [hfill i (by omega), hfill j (by omega)] at hij; exact hij

/-! ## Subprogram 4: Sort Whole Array by `x` (`O(k^2)` steps) -/

def progSortX : Prog :=
  .seq (Prog.block [
    .natAdd fSortL rZero rZero,
    .natAdd fSortR rK rZero
  ])
  (progSortRange 0 true)

lemma progSortX_spec {big : List Instruction} {off k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off progSortX) (hpc : s.pc = off)
    (hBase : FiveBase k target (memOf s)) (hPerm : IsIdxPerm k (idxOf (memOf s))) :
    Exec big off progSortX.len k v target s
      (fun mem => FiveBase k target mem ∧ IsIdxPerm k (idxOf mem) ∧
        RangeSorted v 0 true (idxOf mem) 0 k)
      H (32 * k ^ 2 + 10) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  refine exec_mono (exec_seq (b₂ := 32 * (k - 0) ^ 2 + 5)
    (exec_block (by rfl) hemb1 hpc
      (Q := fun mem => FiveBase k target mem ∧ IsIdxPerm k (idxOf mem) ∧
        mem.natReg fSortL = 0 ∧ mem.natReg fSortR = k) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil, Nat.sub_zero]; omega)
    (fun _ h => h) (fun _ h => h)
  · rcases hBase with ⟨hk, hn, hz, ho, hb, hm, hsx, hf4, h4m, hf5, hrz, ht0, ht1, ht2⟩
    have h1 : instrMem k v target (.natAdd fSortL rZero rZero) (memOf s) =
        (memOf s).putNat fSortL 0 := by simp only [instrMem, hz, Nat.add_zero]
    have h2 : instrMem k v target (.natAdd fSortR rK rZero) ((memOf s).putNat fSortL 0) =
        ((memOf s).putNat fSortL 0).putNat fSortR k := by
      simp only [instrMem, Mem.putNat, Function.update_of_ne (by decide : rK ≠ fSortL),
        Function.update_of_ne (by decide : rZero ≠ fSortL), hk, hz, Nat.add_zero]
    have hnat : ∀ x, (execBlock k v target
        [.natAdd fSortL rZero rZero, .natAdd fSortR rK rZero] (memOf s)).natReg x =
        if x = fSortR then k else if x = fSortL then 0 else (memOf s).natReg x := by
      intro x; simp only [execBlock, h1, h2]; simp only [Mem.putNat, Function.update_apply]
    have hreal : (execBlock k v target
        [.natAdd fSortL rZero rZero, .natAdd fSortR rK rZero] (memOf s)).realReg =
        (memOf s).realReg := by simp only [execBlock, h1, h2]; rfl
    have hidx : idxOf (execBlock k v target
        [.natAdd fSortL rZero rZero, .natAdd fSortR rK rZero] (memOf s)) = idxOf (memOf s) := by
      funext t; dsimp only [idxOf]
      rw [hnat, if_neg (by dsimp [fSortR]; omega), if_neg (by dsimp [fSortL]; omega)]
    refine ⟨fiveBase_of_pres ⟨hk, hn, hz, ho, hb, hm, hsx, hf4, h4m, hf5, hrz, ht0, ht1, ht2⟩
      (fun x hx => by rw [hnat, if_neg (by dsimp [fSortR]; omega), if_neg (by dsimp [fSortL]; omega)])
      (fun _ _ _ => by rw [hreal]),
      by rw [hidx]; exact hPerm, by rw [hnat]; simp, by rw [hnat]; simp⟩
  · intro s₁ hpc₁ ⟨hB₁, hP₁, hL₁, hR₁⟩
    have hsort := progSortRange_spec (v := v) (target := target) (H := H) (L := 0) (R := k) 0 true hemb2 hpc₁
      (Nat.zero_le k) le_rfl hB₁.1 hB₁.2.2.1 hB₁.2.2.2.1 hB₁.2.2.2.2.1 hB₁.2.2.2.2.2.2.2.2.2.2.1 hL₁ hR₁ hP₁
    refine exec_mono hsort le_rfl ?_ (fun _ h => h)
    intro mem ⟨hlow, _, _, hrealP, hperm, _, hsorted⟩
    exact ⟨fiveBase_of_pres hB₁ hlow hrealP, hperm, hsorted⟩

/-! ## Subprogram 5: Populate `y`-Cells and Sort Descending by `z` Inside One `x`-Block -/

def progBuildCells : Prog :=
  .seq (Prog.block [
    .natAdd fBaseQ fBaseP rZero,
    .natAdd fPtrY fRowPtrY rZero
  ])
  (.whileNatLT fBaseQ fBlockEnd (
    .seq (progAddMin fCellEnd fBaseQ fM fBlockEnd)
    (.seq (Prog.block [
      .natAdd fAddr1 rBase fBaseQ,
      .natLoad fTmp1 fAddr1,
      .readPoint frBest fTmp1 1,
      .natAdd fAddr2 fPtrY rOne,
      .natAdd fAddr2 fAddr2 rOne,
      .realStore fAddr2 frBest,
      .natSub fTmp2 fCellEnd rOne,
      .natAdd fAddr1 rBase fTmp2,
      .natLoad fTmp1 fAddr1,
      .readPoint frBest fTmp1 1,
      .natAdd fAddr2 fAddr2 rOne,
      .realStore fAddr2 frBest,
      .natAdd fSortL fBaseQ rZero,
      .natAdd fSortR fCellEnd rZero
    ])
    (.seq (progSortRange 2 false)
      (Prog.block [
        .natAdd fBaseQ fBaseQ fM,
        .natAdd fPtrY fPtrY fFour
      ])))
  ))

/-- Helper: evaluate the 14-instruction `writeMinMaxY` block cleanly. -/
private lemma exec_writeMinMaxY {k Lq Rq p q m : ℕ} {v : ℕ → Vector} {target : Vector}
    {mem : Mem} (hLq_lt_Rq : Lq < Rq) (hRq_le_k : Rq ≤ k)
    (hZ : mem.natReg rZero = 0) (hO : mem.natReg rOne = 1) (hB : mem.natReg rBase = 100)
    (hBQ : mem.natReg fBaseQ = Lq) (hCE : mem.natReg fCellEnd = Rq)
    (hPY : mem.natReg fPtrY = 100 + 4 * (p * m + q))
    (hPerm : IsIdxPerm k (idxOf mem)) :
    let isW := [
      Instruction.natAdd fAddr1 rBase fBaseQ, .natLoad fTmp1 fAddr1, .readPoint frBest fTmp1 1,
      .natAdd fAddr2 fPtrY rOne, .natAdd fAddr2 fAddr2 rOne, .realStore fAddr2 frBest,
      .natSub fTmp2 fCellEnd rOne, .natAdd fAddr1 rBase fTmp2, .natLoad fTmp1 fAddr1,
      .readPoint frBest fTmp1 1, .natAdd fAddr2 fAddr2 rOne, .realStore fAddr2 frBest,
      .natAdd fSortL fBaseQ rZero, .natAdd fSortR fCellEnd rZero]
    let mem' := execBlock k v target isW mem
    (∀ x < 16, mem'.natReg x = mem.natReg x) ∧
    (∀ x, 25 ≤ x → mem'.natReg x = mem.natReg x) ∧
    mem'.natReg fSortL = Lq ∧ mem'.natReg fSortR = Rq ∧
    (∀ x, x ≠ frBest → mem'.realReg x =
      if x = 100 + 4 * (p * m + q) + 3 then v (idxOf mem (Rq - 1)) 1
      else if x = 100 + 4 * (p * m + q) + 2 then v (idxOf mem Lq) 1
      else mem.realReg x) := by
  intro isW mem'
  have h1_lt : idxOf mem Lq < k := hPerm.1 Lq (by omega)
  have h2_lt : idxOf mem (Rq - 1) < k := hPerm.1 (Rq - 1) (by omega)
  set c := p * m + q
  set m1 := mem.putNat fAddr1 (100 + Lq)
  set m2 := m1.putNat fTmp1 (idxOf mem Lq)
  set m3 := m2.putReal frBest (v (idxOf mem Lq) 1)
  set m4 := m3.putNat fAddr2 (100 + 4 * c + 1)
  set m5 := m4.putNat fAddr2 (100 + 4 * c + 2)
  set m6 := m5.putReal (100 + 4 * c + 2) (v (idxOf mem Lq) 1)
  set m7 := m6.putNat fTmp2 (Rq - 1)
  set m8 := m7.putNat fAddr1 (100 + (Rq - 1))
  set m9 := m8.putNat fTmp1 (idxOf mem (Rq - 1))
  set m10 := m9.putReal frBest (v (idxOf mem (Rq - 1)) 1)
  set m11 := m10.putNat fAddr2 (100 + 4 * c + 3)
  set m12 := m11.putReal (100 + 4 * c + 3) (v (idxOf mem (Rq - 1)) 1)
  set m13 := m12.putNat fSortL Lq
  set m14 := m13.putNat fSortR Rq
  have hs1 : instrMem k v target (.natAdd fAddr1 rBase fBaseQ) mem = m1 := by
    simp only [instrMem, m1, hB, hBQ]
  have hs2 : instrMem k v target (.natLoad fTmp1 fAddr1) m1 = m2 := by
    have hne : 100 + Lq ≠ fAddr1 := by dsimp [fAddr1]; omega
    simp only [instrMem, m2, m1, Mem.putNat, Function.update_self, Function.update_of_ne hne, idxOf]
  have hs3 : instrMem k v target (.readPoint frBest fTmp1 1) m2 = m3 := by
    simp only [instrMem, m3, m2, Mem.putNat, Function.update_self, if_pos h1_lt]
  have hs4 : instrMem k v target (.natAdd fAddr2 fPtrY rOne) m3 = m4 := by
    simp only [instrMem, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (by decide : fPtrY ≠ fTmp1),
      Function.update_of_ne (by decide : fPtrY ≠ fAddr1),
      Function.update_of_ne (by decide : rOne ≠ fTmp1),
      Function.update_of_ne (by decide : rOne ≠ fAddr1), hPY, hO]
  have hs5 : instrMem k v target (.natAdd fAddr2 fAddr2 rOne) m4 = m5 := by
    simp only [instrMem, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal, Function.update_self,
      Function.update_of_ne (by decide : rOne ≠ fAddr2),
      Function.update_of_ne (by decide : rOne ≠ fTmp1),
      Function.update_of_ne (by decide : rOne ≠ fAddr1), hO]
  have hs6 : instrMem k v target (.realStore fAddr2 frBest) m5 = m6 := by
    simp only [instrMem, m6, m5, m4, m3, Mem.putNat, Mem.putReal, Function.update_self]
  have hs7 : instrMem k v target (.natSub fTmp2 fCellEnd rOne) m6 = m7 := by
    simp only [instrMem, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (by decide : fCellEnd ≠ fAddr2),
      Function.update_of_ne (by decide : fCellEnd ≠ fTmp1),
      Function.update_of_ne (by decide : fCellEnd ≠ fAddr1),
      Function.update_of_ne (by decide : rOne ≠ fAddr2),
      Function.update_of_ne (by decide : rOne ≠ fTmp1),
      Function.update_of_ne (by decide : rOne ≠ fAddr1), hCE, hO]
  have hs8 : instrMem k v target (.natAdd fAddr1 rBase fTmp2) m7 = m8 := by
    simp only [instrMem, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_self,
      Function.update_of_ne (by decide : rBase ≠ fTmp2),
      Function.update_of_ne (by decide : rBase ≠ fAddr2),
      Function.update_of_ne (by decide : rBase ≠ fTmp1),
      Function.update_of_ne (by decide : rBase ≠ fAddr1), hB]
  have hs9 : instrMem k v target (.natLoad fTmp1 fAddr1) m8 = m9 := by
    have hne1 : 100 + (Rq - 1) ≠ fAddr1 := by dsimp [fAddr1]; omega
    have hne2 : 100 + (Rq - 1) ≠ fTmp2 := by dsimp [fTmp2]; omega
    have hne3 : 100 + (Rq - 1) ≠ fAddr2 := by dsimp [fAddr2]; omega
    have hne4 : 100 + (Rq - 1) ≠ fTmp1 := by dsimp [fTmp1]; omega
    simp only [instrMem, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_of_ne hne3, Function.update_of_ne hne4, idxOf]
  have hs10 : instrMem k v target (.readPoint frBest fTmp1 1) m9 = m10 := by
    simp only [instrMem, m10, m9, Mem.putNat, Function.update_self, if_pos h2_lt]
  have hs11 : instrMem k v target (.natAdd fAddr2 fAddr2 rOne) m10 = m11 := by
    simp only [instrMem, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_self,
      Function.update_of_ne (by decide : fAddr2 ≠ fTmp1),
      Function.update_of_ne (by decide : fAddr2 ≠ fAddr1),
      Function.update_of_ne (by decide : fAddr2 ≠ fTmp2),
      Function.update_of_ne (by decide : rOne ≠ fTmp1),
      Function.update_of_ne (by decide : rOne ≠ fAddr1),
      Function.update_of_ne (by decide : rOne ≠ fTmp2),
      Function.update_of_ne (by decide : rOne ≠ fAddr2), hO]
  have hs12 : instrMem k v target (.realStore fAddr2 frBest) m11 = m12 := by
    simp only [instrMem, m12, m11, m10, Mem.putNat, Mem.putReal, Function.update_self]
  have hs13 : instrMem k v target (.natAdd fSortL fBaseQ rZero) m12 = m13 := by
    simp only [instrMem, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (by decide : fBaseQ ≠ fAddr2),
      Function.update_of_ne (by decide : fBaseQ ≠ fTmp1),
      Function.update_of_ne (by decide : fBaseQ ≠ fAddr1),
      Function.update_of_ne (by decide : fBaseQ ≠ fTmp2),
      Function.update_of_ne (by decide : rZero ≠ fAddr2),
      Function.update_of_ne (by decide : rZero ≠ fTmp1),
      Function.update_of_ne (by decide : rZero ≠ fAddr1),
      Function.update_of_ne (by decide : rZero ≠ fTmp2), hBQ, hZ, Nat.add_zero]
  have hs14 : instrMem k v target (.natAdd fSortR fCellEnd rZero) m13 = m14 := by
    simp only [instrMem, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (by decide : fCellEnd ≠ fSortL),
      Function.update_of_ne (by decide : fCellEnd ≠ fAddr2),
      Function.update_of_ne (by decide : fCellEnd ≠ fTmp1),
      Function.update_of_ne (by decide : fCellEnd ≠ fAddr1),
      Function.update_of_ne (by decide : fCellEnd ≠ fTmp2),
      Function.update_of_ne (by decide : rZero ≠ fSortL),
      Function.update_of_ne (by decide : rZero ≠ fAddr2),
      Function.update_of_ne (by decide : rZero ≠ fTmp1),
      Function.update_of_ne (by decide : rZero ≠ fAddr1),
      Function.update_of_ne (by decide : rZero ≠ fTmp2), hCE, hZ, Nat.add_zero]
  have heq : mem' = m14 := by
    simp only [mem', isW, execBlock, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  rw [heq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (show x ≠ fSortR by dsimp [fSortR]; omega),
      Function.update_of_ne (show x ≠ fSortL by dsimp [fSortL]; omega),
      Function.update_of_ne (show x ≠ fAddr2 by dsimp [fAddr2]; omega),
      Function.update_of_ne (show x ≠ fTmp1 by dsimp [fTmp1]; omega),
      Function.update_of_ne (show x ≠ fAddr1 by dsimp [fAddr1]; omega),
      Function.update_of_ne (show x ≠ fTmp2 by dsimp [fTmp2]; omega)]
  · intro x hx
    simp only [m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (show x ≠ fSortR by dsimp [fSortR]; omega),
      Function.update_of_ne (show x ≠ fSortL by dsimp [fSortL]; omega),
      Function.update_of_ne (show x ≠ fAddr2 by dsimp [fAddr2]; omega),
      Function.update_of_ne (show x ≠ fTmp1 by dsimp [fTmp1]; omega),
      Function.update_of_ne (show x ≠ fAddr1 by dsimp [fAddr1]; omega),
      Function.update_of_ne (show x ≠ fTmp2 by dsimp [fTmp2]; omega)]
  · simp only [m14, m13, Mem.putNat, Function.update_of_ne (by decide : fSortL ≠ fSortR), Function.update_self]
  · simp only [m14, Mem.putNat, Function.update_self]
  · intro x hxb
    simp only [m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne hxb, Function.update_apply]

lemma progBuildCells_spec {big : List Instruction} {off k p : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off progBuildCells) (hpc : s.pc = off)
    (hBase : FiveBase k target (memOf s)) (hPerm : IsIdxPerm k (idxOf (memOf s)))
    (hp_lt : p * (cubeCeil k) ^ 2 < k)
    (hBP : (memOf s).natReg fBaseP = p * (cubeCeil k) ^ 2)
    (hBE : (memOf s).natReg fBlockEnd = min ((p + 1) * (cubeCeil k) ^ 2) k)
    (hPX : (memOf s).natReg fPtrX = 100 + 4 * p)
    (hRY : (memOf s).natReg fRowPtrY = 100 + 4 * (p * cubeCeil k))
    (hSortY : RangeSorted v 1 true (idxOf (memOf s))
      (p * (cubeCeil k) ^ 2) (min ((p + 1) * (cubeCeil k) ^ 2) k)) :
    let m := cubeCeil k
    let Lp := p * m ^ 2
    let Rp := min ((p + 1) * m ^ 2) k
    Exec big off progBuildCells.len k v target s
      (fun mem =>
        FiveBase k target mem ∧
        IsIdxPerm k (idxOf mem) ∧
        mem.natReg fBaseP = Lp ∧ mem.natReg fBlockEnd = Rp ∧
        mem.natReg fPtrX = 100 + 4 * p ∧ mem.natReg fRowPtrY = 100 + 4 * (p * m) ∧
        (∀ t, t < Lp ∨ Rp ≤ t → idxOf mem t = idxOf (memOf s) t) ∧
        (∀ t, Lp ≤ t → t < Rp → ∃ t', Lp ≤ t' ∧ t' < Rp ∧ idxOf mem t = idxOf (memOf s) t') ∧
        (∀ x, x ≠ frBest → x ≠ frCur →
          (∀ q < m, x ≠ 100 + 4 * (p * m + q) + 2 ∧ x ≠ 100 + 4 * (p * m + q) + 3) →
          mem.realReg x = (memOf s).realReg x) ∧
        (∀ q, q < m → Lp + q * m < Rp →
          ∀ i, Lp + q * m ≤ i → i < min (Lp + (q + 1) * m) Rp →
            mem.realReg (100 + 4 * (p * m + q) + 2) ≤ v (idxOf mem i) 1 ∧
            v (idxOf mem i) 1 ≤ mem.realReg (100 + 4 * (p * m + q) + 3)) ∧
        (∀ q₁ q₂, q₁ < q₂ → q₂ < m → Lp + q₂ * m < Rp →
          mem.realReg (100 + 4 * (p * m + q₁) + 3) ≤
            mem.realReg (100 + 4 * (p * m + q₂) + 2)) ∧
        (∀ q, q < m → Lp + q * m < Rp →
          RangeSorted v 2 false (idxOf mem) (Lp + q * m) (min (Lp + (q + 1) * m) Rp)))
      H (60 * (Rp - Lp) ^ 2 + 5) := by
  intro m Lp Rp
  have hm_pos : 1 ≤ m := cubeCeil_pos k
  have hLp_lt_Rp : Lp < Rp := by
    have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
    have : (p + 1) * m ^ 2 = p * m ^ 2 + m ^ 2 := by ring
    have hlt_m : p * m ^ 2 < k := hp_lt
    dsimp only [Lp, Rp]; omega
  have hRp_le_k : Rp ≤ k := Nat.min_le_right _ _
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let m0 := memOf s
  let arrY := idxOf m0
  have hSortY' : RangeSorted v 1 true arrY Lp Rp := hSortY
  let CellInv : Mem → Prop := fun mem =>
    FiveBase k target mem ∧
    IsIdxPerm k (idxOf mem) ∧
    mem.natReg fBaseP = Lp ∧ mem.natReg fBlockEnd = Rp ∧
    mem.natReg fPtrX = 100 + 4 * p ∧ mem.natReg fRowPtrY = 100 + 4 * (p * m) ∧
    (∃ q ≤ m, mem.natReg fBaseQ = Lp + q * m ∧ mem.natReg fPtrY = 100 + 4 * (p * m + q) ∧
      (∀ t, t < Lp ∨ min (Lp + q * m) Rp ≤ t → idxOf mem t = arrY t) ∧
      (∀ t, Lp ≤ t → t < Rp → ∃ t', Lp ≤ t' ∧ t' < Rp ∧ idxOf mem t = arrY t') ∧
      (∀ x, x ≠ frBest → x ≠ frCur →
        (∀ q' < q, x ≠ 100 + 4 * (p * m + q') + 2 ∧ x ≠ 100 + 4 * (p * m + q') + 3) →
        mem.realReg x = m0.realReg x) ∧
      (∀ q' < q, Lp + q' * m < Rp →
        mem.realReg (100 + 4 * (p * m + q') + 2) = v (arrY (Lp + q' * m)) 1 ∧
        mem.realReg (100 + 4 * (p * m + q') + 3) = v (arrY (min (Lp + (q' + 1) * m) Rp - 1)) 1 ∧
        (∀ i, Lp + q' * m ≤ i → i < min (Lp + (q' + 1) * m) Rp →
          mem.realReg (100 + 4 * (p * m + q') + 2) ≤ v (idxOf mem i) 1 ∧
          v (idxOf mem i) 1 ≤ mem.realReg (100 + 4 * (p * m + q') + 3)) ∧
        RangeSorted v 2 false (idxOf mem) (Lp + q' * m) (min (Lp + (q' + 1) * m) Rp)))
  let Φq : Mem → ℕ := fun mem => 60 * (Rp - min (mem.natReg fBaseQ) Rp) ^ 2
  refine exec_mono (exec_seq (b₂ := 60 * (Rp - Lp) ^ 2 + 1)
    (exec_block (by rfl) hemb1 hpc (Q := fun mem => CellInv mem ∧ Φq mem = 60 * (Rp - Lp) ^ 2) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · have hz' : m0.natReg rZero = 0 := hBase.2.2.1
    have hBP' : m0.natReg fBaseP = Lp := hBP
    have hBE' : m0.natReg fBlockEnd = Rp := hBE
    have hRY' : m0.natReg fRowPtrY = 100 + 4 * (p * m) := hRY
    have h1 : instrMem k v target (.natAdd fBaseQ fBaseP rZero) m0 = m0.putNat fBaseQ Lp := by
      simp only [instrMem, hBP', hz', Nat.add_zero]
    have h2 : instrMem k v target (.natAdd fPtrY fRowPtrY rZero) (m0.putNat fBaseQ Lp) =
        (m0.putNat fBaseQ Lp).putNat fPtrY (100 + 4 * (p * m)) := by
      simp only [instrMem, Mem.putNat, Function.update_of_ne (by decide : fRowPtrY ≠ fBaseQ),
        Function.update_of_ne (by decide : rZero ≠ fBaseQ), hRY', hz', Nat.add_zero]
    have hnat : ∀ x, (execBlock k v target
        [.natAdd fBaseQ fBaseP rZero, .natAdd fPtrY fRowPtrY rZero] m0).natReg x =
        if x = fPtrY then 100 + 4 * (p * m)
        else if x = fBaseQ then Lp else m0.natReg x := by
      intro x; simp only [execBlock, h1, h2]; simp only [Mem.putNat, Function.update_apply]
    have hreal : (execBlock k v target
        [.natAdd fBaseQ fBaseP rZero, .natAdd fPtrY fRowPtrY rZero] m0).realReg = m0.realReg := by
      simp only [execBlock, h1, h2]; rfl
    have hidx : idxOf (execBlock k v target
        [.natAdd fBaseQ fBaseP rZero, .natAdd fPtrY fRowPtrY rZero] m0) = arrY := by
      funext t; dsimp only [idxOf, arrY]
      rw [hnat, if_neg (by dsimp [fPtrY]; omega), if_neg (by dsimp [fBaseQ]; omega)]
    refine ⟨⟨fiveBase_of_pres hBase
      (fun x hx => by rw [hnat, if_neg (by dsimp [fPtrY]; omega), if_neg (by dsimp [fBaseQ]; omega)])
      (fun _ _ _ => by rw [hreal]),
      by rw [hidx]; exact hPerm,
      by rw [hnat]; simp [hBP'],
      by rw [hnat]; simp [hBE'],
      by rw [hnat]; simp [m0, hPX],
      by rw [hnat]; simp [hRY'],
      ⟨0, Nat.zero_le m, by rw [hnat]; simp, by rw [hnat]; simp,
        fun t _ => by rw [hidx],
        fun t ht1 ht2 => ⟨t, ht1, ht2, by rw [hidx]⟩,
        fun _ _ _ _ => by rw [hreal],
        fun q' hq' => absurd hq' (Nat.not_lt_zero _)⟩⟩, ?_⟩
    dsimp only [Φq]
    rw [hnat, if_neg (by decide), if_pos rfl, Nat.min_eq_left (le_of_lt hLp_lt_Rp)]
  · intro s₁ hpc₁ ⟨hC₁, hΦ₁⟩
    have hwhile := exec_whileNatLT_potential (k := k) (v := v) (target := target) (H := H)
      (Inv := CellInv) (Φ := Φq) hemb2
      (fun s₂ hpc₂ hC₂ hlt₂ => by
        rcases hC₂ with ⟨hB₂, hP₂, hBP₂, hBE₂, hPX₂, hRY₂, q, hqle, hBQ₂, hPY₂, hout₂, hcl₂, hreal₂, hcells₂⟩
        have hLq_lt_Rp : Lp + q * m < Rp := by rw [hBQ₂, hBE₂] at hlt₂; exact hlt₂
        have hq_lt_m : q < m := by
          have hRp_le : Rp ≤ (p + 1) * m ^ 2 := Nat.min_le_left _ _
          have hmul : (p + 1) * m ^ 2 = Lp + m * m := by dsimp only [Lp]; ring
          have : q * m < m * m := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        let Lq := Lp + q * m
        let Rq := min (Lp + (q + 1) * m) Rp
        let len := Rq - Lq
        have hLq_add_m : Lq + m = Lp + (q + 1) * m := by dsimp only [Lq]; ring
        have hLq_lt_Rq : Lq < Rq := by dsimp only [Rq, Lq]; omega
        have hlen_pos : 1 ≤ len := by dsimp only [len]; omega
        have hlen_le_A : len ≤ Rp - Lq := by dsimp only [len, Rq]; omega
        have hRq_le_Rp : Rq ≤ Rp := Nat.min_le_right _ _
        have hbody := embeds_whileNatLT_body hemb2
        have hb1 := embeds_seq_left hbody
        have hb234 := embeds_seq_right hbody
        have hb2 := embeds_seq_left hb234
        have hb34 := embeds_seq_right hb234
        have hb3 := embeds_seq_left hb34
        have hb4 := embeds_seq_right hb34
        let stepCost := 32 * len ^ 2 + 24
        have hdrop_ineq : 60 * (Rp - Rq) ^ 2 + stepCost + 2 ≤ 60 * (Rp - Lq) ^ 2 := by
          have hsq := sq_sub_drop (A := Rp - Lq) (B := len) hlen_le_A
          have hsub : Rp - Lq - len = Rp - Rq := by dsimp only [len, Rq, Lq]; omega
          rw [hsub] at hsq
          have h1 : 26 ≤ 28 * len ^ 2 := by
            have : 1 ≤ len ^ 2 := Nat.one_le_pow 2 len hlen_pos
            omega
          dsimp only [stepCost]
          omega
        have hΦ_eq : Φq (memOf s₂) = 60 * (Rp - Lq) ^ 2 := by
          dsimp only [Φq, Lq]
          rw [hBQ₂, Nat.min_eq_left (le_of_lt hLq_lt_Rp)]
        refine ⟨stepCost, by rw [hΦ_eq]; omega, ?_⟩
        refine exec_mono (exec_seq (b₂ := 32 * len ^ 2 + 21)
          (progAddMin_spec hb1 hpc₂ (by decide) (by decide) hB₂.2.2.1) ?_)
          (by dsimp only [stepCost]; omega) (fun _ h => h) (fun _ h => h)
        intro s₃ hpc₃ hm₃
        have hCE_val : min ((memOf s₂).natReg fBaseQ + (memOf s₂).natReg fM) ((memOf s₂).natReg fBlockEnd) = Rq := by
          rw [hBQ₂, hB₂.2.2.2.2.2.1, hBE₂]; dsimp only [Rq]; rw [hLq_add_m]
        rw [hCE_val] at hm₃
        have hB₃ : FiveBase k target (memOf s₃) :=
          fiveBase_of_pres hB₂
            (fun x hx => by simp only [hm₃, Mem.putNat, Function.update_of_ne (show x ≠ fCellEnd by dsimp [fCellEnd]; omega)])
            (fun _ _ _ => by rw [hm₃]; rfl)
        have hidx₃ : idxOf (memOf s₃) = idxOf (memOf s₂) := by
          funext t; dsimp only [idxOf]
          simp only [hm₃, Mem.putNat, Function.update_of_ne (show 100 + t ≠ fCellEnd by dsimp [fCellEnd]; omega)]
        have hP₃ : IsIdxPerm k (idxOf (memOf s₃)) := by rw [hidx₃]; exact hP₂
        have hBQ₃ : (memOf s₃).natReg fBaseQ = Lq := by
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fBaseQ ≠ fCellEnd)]; exact hBQ₂
        have hCE₃ : (memOf s₃).natReg fCellEnd = Rq := by
          simp only [hm₃, Mem.putNat, Function.update_self]
        have hPY₃ : (memOf s₃).natReg fPtrY = 100 + 4 * (p * m + q) := by
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fPtrY ≠ fCellEnd)]; exact hPY₂
        refine exec_mono (exec_seq (b₂ := 32 * len ^ 2 + 7)
          (exec_block (by rfl) hb2 hpc₃
            (Q := fun mem =>
              (∀ x < 16, mem.natReg x = (memOf s₃).natReg x) ∧
              (∀ x, 25 ≤ x → mem.natReg x = (memOf s₃).natReg x) ∧
              mem.natReg fSortL = Lq ∧ mem.natReg fSortR = Rq ∧
              (∀ x, x ≠ frBest → mem.realReg x =
                if x = 100 + 4 * (p * m + q) + 3 then v (idxOf (memOf s₃) (Rq - 1)) 1
                else if x = 100 + 4 * (p * m + q) + 2 then v (idxOf (memOf s₃) Lq) 1
                else (memOf s₃).realReg x))
            (exec_writeMinMaxY hLq_lt_Rq (by omega) hB₃.2.2.1 hB₃.2.2.2.1 hB₃.2.2.2.2.1 hBQ₃ hCE₃ hPY₃ hP₃)) ?_)
          (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
        intro s₄ hpc₄ ⟨hlow₄, hhi₄, hSL₄, hSR₄, hreal₄⟩
        have hidx₄ : idxOf (memOf s₄) = idxOf (memOf s₂) := by
          funext t; dsimp only [idxOf]; rw [hhi₄ (100 + t) (by omega)]; exact congrFun hidx₃ t
        have hB₄' : FiveBase k target (memOf s₄) := by
          rcases hB₃ with ⟨hk, hn, hz, ho, hb, hm', hsx, hf4, h4m, hf5, hrz, ht0, ht1, ht2⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hlow₄ rK (by decide)]; exact hk
          · rw [hlow₄ rN (by decide)]; exact hn
          · rw [hlow₄ rZero (by decide)]; exact hz
          · rw [hlow₄ rOne (by decide)]; exact ho
          · rw [hlow₄ rBase (by decide)]; exact hb
          · rw [hlow₄ fM (by decide)]; exact hm'
          · rw [hlow₄ fSX (by decide)]; exact hsx
          · rw [hlow₄ fFour (by decide)]; exact hf4
          · rw [hlow₄ fFourM (by decide)]; exact h4m
          · rw [hlow₄ fFive (by decide)]; exact hf5
          · rw [hreal₄ rrZero (by decide), if_neg (by dsimp [rrZero]; omega), if_neg (by dsimp [rrZero]; omega)]; exact hrz
          · rw [hreal₄ frT0 (by decide), if_neg (by dsimp [frT0]; omega), if_neg (by dsimp [frT0]; omega)]; exact ht0
          · rw [hreal₄ frT1 (by decide), if_neg (by dsimp [frT1]; omega), if_neg (by dsimp [frT1]; omega)]; exact ht1
          · rw [hreal₄ frT2 (by decide), if_neg (by dsimp [frT2]; omega), if_neg (by dsimp [frT2]; omega)]; exact ht2
        have hsort := progSortRange_spec (v := v) (target := target) (H := H) (L := Lq) (R := Rq) 2 false hb3 hpc₄
          (le_of_lt hLq_lt_Rq) (by omega) hB₄'.1 hB₄'.2.2.1 hB₄'.2.2.2.1 hB₄'.2.2.2.2.1
          hB₄'.2.2.2.2.2.2.2.2.2.2.1 hSL₄ hSR₄ (by rw [hidx₄]; exact hP₂)
        refine exec_mono (exec_seq (b₂ := 2) hsort ?_) (by dsimp only [len]; omega) (fun _ h => h) (fun _ h => h)
        intro s₅ hpc₅ ⟨hlow₅, hmid₅, hout₅, hreal₅, hperm₅, hcl₅, hsorted₅⟩
        have hB₅ : FiveBase k target (memOf s₅) := fiveBase_of_pres hB₄' hlow₅ hreal₅
        have hBQ₅ : (memOf s₅).natReg fBaseQ = Lq := by
          rw [hmid₅ fBaseQ (by decide) (by decide), hhi₄ fBaseQ (by decide)]; exact hBQ₃
        have hPY₅ : (memOf s₅).natReg fPtrY = 100 + 4 * (p * m + q) := by
          rw [hmid₅ fPtrY (by decide) (by decide), hhi₄ fPtrY (by decide)]; exact hPY₃
        have hBP₅ : (memOf s₅).natReg fBaseP = Lp := by
          rw [hmid₅ fBaseP (by decide) (by decide), hhi₄ fBaseP (by decide)]
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fBaseP ≠ fCellEnd)]; exact hBP₂
        have hBE₅ : (memOf s₅).natReg fBlockEnd = Rp := by
          rw [hmid₅ fBlockEnd (by decide) (by decide), hhi₄ fBlockEnd (by decide)]
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fBlockEnd ≠ fCellEnd)]; exact hBE₂
        have hPX₅ : (memOf s₅).natReg fPtrX = 100 + 4 * p := by
          rw [hmid₅ fPtrX (by decide) (by decide), hhi₄ fPtrX (by decide)]
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fPtrX ≠ fCellEnd)]; exact hPX₂
        have hRY₅ : (memOf s₅).natReg fRowPtrY = 100 + 4 * (p * m) := by
          rw [hmid₅ fRowPtrY (by decide) (by decide), hhi₄ fRowPtrY (by decide)]
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fRowPtrY ≠ fCellEnd)]; exact hRY₂
        refine exec_block (by rfl) hb4 hpc₅ ?_
        have h1 : instrMem k v target (.natAdd fBaseQ fBaseQ fM) (memOf s₅) =
            (memOf s₅).putNat fBaseQ (Lp + (q + 1) * m) := by
          simp only [instrMem, hBQ₅, hB₅.2.2.2.2.2.1]
          congr 1
        have h2 : instrMem k v target (.natAdd fPtrY fPtrY fFour)
            ((memOf s₅).putNat fBaseQ (Lp + (q + 1) * m)) =
            ((memOf s₅).putNat fBaseQ (Lp + (q + 1) * m)).putNat fPtrY (100 + 4 * (p * m + (q + 1))) := by
          simp only [instrMem, Mem.putNat, Function.update_of_ne (by decide : fPtrY ≠ fBaseQ),
            Function.update_of_ne (by decide : fFour ≠ fBaseQ), hPY₅, hB₅.2.2.2.2.2.2.2.1]
          congr 1
        let m6 := execBlock k v target [.natAdd fBaseQ fBaseQ fM, .natAdd fPtrY fPtrY fFour] (memOf s₅)
        have hnat₆ : ∀ x, m6.natReg x =
            if x = fPtrY then 100 + 4 * (p * m + (q + 1))
            else if x = fBaseQ then Lp + (q + 1) * m
            else (memOf s₅).natReg x := by
          intro x; simp only [m6, execBlock, h1, h2]; simp only [Mem.putNat, Function.update_apply]
        have hreal₆ : m6.realReg = (memOf s₅).realReg := by simp only [m6, execBlock, h1, h2]; rfl
        have hidx₆ : idxOf m6 = idxOf (memOf s₅) := by
          funext t; dsimp only [idxOf]
          rw [hnat₆, if_neg (by dsimp [fPtrY]; omega), if_neg (by dsimp [fBaseQ]; omega)]
        have harrY_Lq : idxOf (memOf s₂) Lq = arrY Lq := hout₂ Lq (Or.inr (by dsimp only [Lq]; omega))
        have harrY_Rq1 : idxOf (memOf s₂) (Rq - 1) = arrY (Rq - 1) :=
          hout₂ (Rq - 1) (Or.inr (by dsimp only [Rq, Lq]; omega))
        have hminY_val : m6.realReg (100 + 4 * (p * m + q) + 2) = v (arrY Lq) 1 := by
          rw [hreal₆, hreal₅ _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega),
            hreal₄ _ (by dsimp [frBest]; omega), if_neg (by omega), if_pos rfl, hidx₃, harrY_Lq]
        have hmaxY_val : m6.realReg (100 + 4 * (p * m + q) + 3) = v (arrY (Rq - 1)) 1 := by
          rw [hreal₆, hreal₅ _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega),
            hreal₄ _ (by dsimp [frBest]; omega), if_pos rfl, hidx₃, harrY_Rq1]
        refine ⟨⟨fiveBase_of_pres hB₅
          (fun x hx => by rw [hnat₆, if_neg (by dsimp [fPtrY]; omega), if_neg (by dsimp [fBaseQ]; omega)])
          (fun _ _ _ => by rw [hreal₆]),
          by rw [hidx₆]; exact hperm₅,
          by rw [hnat₆]; simp [hBP₅],
          by rw [hnat₆]; simp [hBE₅],
          by rw [hnat₆]; simp [hPX₅],
          by rw [hnat₆]; simp [hRY₅],
          ⟨q + 1, by omega, by rw [hnat₆]; simp, by rw [hnat₆]; simp, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
        · intro t ht
          rw [hidx₆]
          have ht_out : t < Lq ∨ Rq ≤ t := by
            rcases ht with h1 | h2
            · exact Or.inl (by dsimp only [Lq]; omega)
            · exact Or.inr h2
          rw [hout₅ t ht_out, hidx₄]
          apply hout₂ t
          rcases ht with h1 | h2
          · exact Or.inl h1
          · have hle : Lp + q * m ≤ Lp + (q + 1) * m := by
              have := Nat.mul_le_mul_right m (Nat.le_succ q); omega
            exact Or.inr (by omega)
        · intro t ht1 ht2
          rw [hidx₆]
          by_cases hcell : Lq ≤ t ∧ t < Rq
          · rcases hcl₅ t hcell.1 hcell.2 with ⟨t', ht'1, ht'2, ht'eq⟩
            rw [ht'eq, hidx₄]
            exact hcl₂ t' (by dsimp only [Lq] at ht'1; omega) (by omega)
          · have ht_out : t < Lq ∨ Rq ≤ t := by omega
            rw [hout₅ t ht_out, hidx₄]
            exact hcl₂ t ht1 ht2
        · intro x hx1 hx2 hall
          rw [hreal₆, hreal₅ x hx1 hx2, hreal₄ x hx1,
            if_neg (hall q (Nat.lt_succ_self q)).2, if_neg (hall q (Nat.lt_succ_self q)).1]
          have : (memOf s₃).realReg x = (memOf s₂).realReg x := by rw [hm₃]; rfl
          rw [this]
          exact hreal₂ x hx1 hx2 (fun q' hq' => hall q' (by omega))
        · intro q' hq' hlt'
          by_cases hqeq : q' = q
          · subst hqeq
            refine ⟨hminY_val, hmaxY_val, ?_, by rw [hidx₆]; exact hsorted₅⟩
            intro i hi1 hi2
            rw [hminY_val, hmaxY_val, hidx₆]
            rcases hcl₅ i hi1 hi2 with ⟨t', ht'1, ht'2, ht'eq⟩
            rw [ht'eq, hidx₄, hout₂ t' (Or.inr (by dsimp only [Lq] at ht'1; omega))]
            have hle1 : v (arrY Lq) 1 ≤ v (arrY t') 1 :=
              hSortY' Lq t' (by dsimp only [Lq]; omega) ht'1 (by omega)
            have hle2 : v (arrY t') 1 ≤ v (arrY (Rq - 1)) 1 :=
              hSortY' t' (Rq - 1) (by dsimp only [Lq] at ht'1; omega) (by omega) (by omega)
            exact ⟨hle1, hle2⟩
          · have hq'_lt : q' < q := by omega
            have hprev := hcells₂ q' hq'_lt hlt'
            have hne2 : 100 + 4 * (p * m + q') + 2 ≠ 100 + 4 * (p * m + q) + 2 := by omega
            have hne3 : 100 + 4 * (p * m + q') + 2 ≠ 100 + 4 * (p * m + q) + 3 := by omega
            have hne2' : 100 + 4 * (p * m + q') + 3 ≠ 100 + 4 * (p * m + q) + 2 := by omega
            have hne3' : 100 + 4 * (p * m + q') + 3 ≠ 100 + 4 * (p * m + q) + 3 := by omega
            have hr2 : m6.realReg (100 + 4 * (p * m + q') + 2) =
                (memOf s₂).realReg (100 + 4 * (p * m + q') + 2) := by
              rw [hreal₆, hreal₅ _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega),
                hreal₄ _ (by dsimp [frBest]; omega), if_neg hne3, if_neg hne2, hm₃]; rfl
            have hr3 : m6.realReg (100 + 4 * (p * m + q') + 3) =
                (memOf s₂).realReg (100 + 4 * (p * m + q') + 3) := by
              rw [hreal₆, hreal₅ _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega),
                hreal₄ _ (by dsimp [frBest]; omega), if_neg hne3', if_neg hne2', hm₃]; rfl
            have hcell_eq : ∀ i, Lp + q' * m ≤ i → i < min (Lp + (q' + 1) * m) Rp →
                idxOf m6 i = idxOf (memOf s₂) i := by
              intro i hi1 hi2
              have hlt_Lq : i < Lq := by
                have : (q' + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
                dsimp only [Lq]; omega
              rw [hidx₆, hout₅ i (Or.inl hlt_Lq), hidx₄]
            refine ⟨by rw [hr2]; exact hprev.1, by rw [hr3]; exact hprev.2.1, ?_, ?_⟩
            · intro i hi1 hi2
              rw [hr2, hr3, hcell_eq i hi1 hi2]
              exact hprev.2.2.1 i hi1 hi2
            · intro a b ha hab hb
              rw [hcell_eq a ha (by omega), hcell_eq b (by omega) hb]
              exact hprev.2.2.2 a b ha hab hb
        · rw [hΦ_eq]
          dsimp only [Φq]
          rw [hnat₆, if_neg (by decide), if_pos rfl]
          exact hdrop_ineq)
      (Φq (memOf s₁)) s₁ hpc₁ hC₁ le_rfl
    rw [hΦ₁] at hwhile
    refine exec_mono hwhile le_rfl ?_ (fun _ h => h)
    intro mem ⟨⟨hB, hP, hBP', hBE', hPX', hRY', q, hqle, hBQ', hPY', hout, hcl, hreal, hcells⟩, hge, _⟩
    have hdone_q : Rp ≤ Lp + q * m := by rw [hBQ', hBE'] at hge; exact hge
    have hmin_eq : min (Lp + q * m) Rp = Rp := Nat.min_eq_right hdone_q
    refine ⟨hB, hP, hBP', hBE', hPX', hRY',
      fun t ht => hout t (by rw [hmin_eq]; exact ht),
      hcl,
      fun x hx1 hx2 hall => hreal x hx1 hx2 (fun q' hq' => hall q' (by omega)),
      ?_, ?_, ?_⟩
    · intro q' hq' hlt'
      have hq'_lt : q' < q := by
        by_contra hge'
        have : q * m ≤ q' * m := Nat.mul_le_mul_right m (by omega)
        omega
      exact (hcells q' hq'_lt hlt').2.2.1
    · intro q₁ q₂ h12 hq2 hlt2
      have hq2_lt : q₂ < q := by
        by_contra hge'
        have : q * m ≤ q₂ * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hq1_lt : q₁ < q := by omega
      have hlt1 : Lp + q₁ * m < Rp := by
        have : q₁ * m ≤ q₂ * m := Nat.mul_le_mul_right m (by omega)
        omega
      rw [(hcells q₁ hq1_lt hlt1).2.1, (hcells q₂ hq2_lt hlt2).1]
      have hidx_le : min (Lp + (q₁ + 1) * m) Rp - 1 ≤ Lp + q₂ * m := by
        have : (q₁ + 1) * m ≤ q₂ * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hidx_ge : Lp ≤ min (Lp + (q₁ + 1) * m) Rp - 1 := by
        have : Lp + (q₁ + 1) * m = Lp + q₁ * m + m := by ring
        omega
      exact hSortY _ _ hidx_ge hidx_le hlt2
    · intro q' hq' hlt'
      have hq'_lt : q' < q := by
        by_contra hge'
        have : q * m ≤ q' * m := Nat.mul_le_mul_right m (by omega)
        omega
      exact (hcells q' hq'_lt hlt').2.2.2

/-! ## Subprogram 6: Populate All `x`-Blocks and Build the Complete 2D Grid -/

def progBuildBlocks : Prog :=
  .seq (Prog.block [
    .natConst fBaseP 0,
    .natConst fPtrX 100,
    .natConst fRowPtrY 100
  ])
  (.whileNatLT fBaseP rK (
    .seq (progAddMin fBlockEnd fBaseP fSX rK)
    (.seq (Prog.block [
      .natAdd fAddr1 rBase fBaseP,
      .natLoad fTmp1 fAddr1,
      .readPoint frBest fTmp1 0,
      .realStore fPtrX frBest,
      .natSub fTmp2 fBlockEnd rOne,
      .natAdd fAddr1 rBase fTmp2,
      .natLoad fTmp1 fAddr1,
      .readPoint frBest fTmp1 0,
      .natAdd fAddr2 fPtrX rOne,
      .realStore fAddr2 frBest,
      .natAdd fSortL fBaseP rZero,
      .natAdd fSortR fBlockEnd rZero
    ])
    (.seq (progSortRange 1 true)
    (.seq progBuildCells
      (Prog.block [
        .natAdd fBaseP fBaseP fSX,
        .natAdd fPtrX fPtrX fFour,
        .natAdd fRowPtrY fRowPtrY fFourM
      ]))))
  ))

/-- Helper: evaluate the 12-instruction `writeMinMaxX` block cleanly. -/
private lemma exec_writeMinMaxX {k Lp Rp p : ℕ} {v : ℕ → Vector} {target : Vector}
    {mem : Mem} (hLp_lt_Rp : Lp < Rp) (hRp_le_k : Rp ≤ k)
    (hZ : mem.natReg rZero = 0) (hO : mem.natReg rOne = 1) (hB : mem.natReg rBase = 100)
    (hBP : mem.natReg fBaseP = Lp) (hBE : mem.natReg fBlockEnd = Rp)
    (hPX : mem.natReg fPtrX = 100 + 4 * p)
    (hPerm : IsIdxPerm k (idxOf mem)) :
    let isW := [
      Instruction.natAdd fAddr1 rBase fBaseP, .natLoad fTmp1 fAddr1, .readPoint frBest fTmp1 0,
      .realStore fPtrX frBest, .natSub fTmp2 fBlockEnd rOne, .natAdd fAddr1 rBase fTmp2,
      .natLoad fTmp1 fAddr1, .readPoint frBest fTmp1 0, .natAdd fAddr2 fPtrX rOne,
      .realStore fAddr2 frBest, .natAdd fSortL fBaseP rZero, .natAdd fSortR fBlockEnd rZero]
    let mem' := execBlock k v target isW mem
    (∀ x < 16, mem'.natReg x = mem.natReg x) ∧
    (∀ x, 25 ≤ x → mem'.natReg x = mem.natReg x) ∧
    mem'.natReg fSortL = Lp ∧ mem'.natReg fSortR = Rp ∧
    (∀ x, x ≠ frBest → mem'.realReg x =
      if x = 100 + 4 * p + 1 then v (idxOf mem (Rp - 1)) 0
      else if x = 100 + 4 * p then v (idxOf mem Lp) 0
      else mem.realReg x) := by
  intro isW mem'
  have h1_lt : idxOf mem Lp < k := hPerm.1 Lp (by omega)
  have h2_lt : idxOf mem (Rp - 1) < k := hPerm.1 (Rp - 1) (by omega)
  set m1 := mem.putNat fAddr1 (100 + Lp)
  set m2 := m1.putNat fTmp1 (idxOf mem Lp)
  set m3 := m2.putReal frBest (v (idxOf mem Lp) 0)
  set m4 := m3.putReal (100 + 4 * p) (v (idxOf mem Lp) 0)
  set m5 := m4.putNat fTmp2 (Rp - 1)
  set m6 := m5.putNat fAddr1 (100 + (Rp - 1))
  set m7 := m6.putNat fTmp1 (idxOf mem (Rp - 1))
  set m8 := m7.putReal frBest (v (idxOf mem (Rp - 1)) 0)
  set m9 := m8.putNat fAddr2 (100 + 4 * p + 1)
  set m10 := m9.putReal (100 + 4 * p + 1) (v (idxOf mem (Rp - 1)) 0)
  set m11 := m10.putNat fSortL Lp
  set m12 := m11.putNat fSortR Rp
  have hs1 : instrMem k v target (.natAdd fAddr1 rBase fBaseP) mem = m1 := by
    simp only [instrMem, m1, hB, hBP]
  have hs2 : instrMem k v target (.natLoad fTmp1 fAddr1) m1 = m2 := by
    have hne : 100 + Lp ≠ fAddr1 := by dsimp [fAddr1]; omega
    simp only [instrMem, m2, m1, Mem.putNat, Function.update_self, Function.update_of_ne hne, idxOf]
  have hs3 : instrMem k v target (.readPoint frBest fTmp1 0) m2 = m3 := by
    simp only [instrMem, m3, m2, Mem.putNat, Function.update_self, if_pos h1_lt]
  have hs4 : instrMem k v target (.realStore fPtrX frBest) m3 = m4 := by
    simp only [instrMem, m4, m3, m2, m1, Mem.putNat, Mem.putReal, Function.update_self,
      Function.update_of_ne (by decide : fPtrX ≠ fTmp1),
      Function.update_of_ne (by decide : fPtrX ≠ fAddr1), hPX]
  have hs5 : instrMem k v target (.natSub fTmp2 fBlockEnd rOne) m4 = m5 := by
    simp only [instrMem, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (by decide : fBlockEnd ≠ fTmp1),
      Function.update_of_ne (by decide : fBlockEnd ≠ fAddr1),
      Function.update_of_ne (by decide : rOne ≠ fTmp1),
      Function.update_of_ne (by decide : rOne ≠ fAddr1), hBE, hO]
  have hs6 : instrMem k v target (.natAdd fAddr1 rBase fTmp2) m5 = m6 := by
    simp only [instrMem, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal, Function.update_self,
      Function.update_of_ne (by decide : rBase ≠ fTmp2),
      Function.update_of_ne (by decide : rBase ≠ fTmp1),
      Function.update_of_ne (by decide : rBase ≠ fAddr1), hB]
  have hs7 : instrMem k v target (.natLoad fTmp1 fAddr1) m6 = m7 := by
    have hne1 : 100 + (Rp - 1) ≠ fAddr1 := by dsimp [fAddr1]; omega
    have hne2 : 100 + (Rp - 1) ≠ fTmp2 := by dsimp [fTmp2]; omega
    have hne3 : 100 + (Rp - 1) ≠ fTmp1 := by dsimp [fTmp1]; omega
    simp only [instrMem, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_of_ne hne3, idxOf]
  have hs8 : instrMem k v target (.readPoint frBest fTmp1 0) m7 = m8 := by
    simp only [instrMem, m8, m7, Mem.putNat, Function.update_self, if_pos h2_lt]
  have hs9 : instrMem k v target (.natAdd fAddr2 fPtrX rOne) m8 = m9 := by
    simp only [instrMem, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (by decide : fPtrX ≠ fTmp1),
      Function.update_of_ne (by decide : fPtrX ≠ fAddr1),
      Function.update_of_ne (by decide : fPtrX ≠ fTmp2),
      Function.update_of_ne (by decide : rOne ≠ fTmp1),
      Function.update_of_ne (by decide : rOne ≠ fAddr1),
      Function.update_of_ne (by decide : rOne ≠ fTmp2), hPX, hO]
  have hs10 : instrMem k v target (.realStore fAddr2 frBest) m9 = m10 := by
    simp only [instrMem, m10, m9, m8, Mem.putNat, Mem.putReal, Function.update_self]
  have hs11 : instrMem k v target (.natAdd fSortL fBaseP rZero) m10 = m11 := by
    simp only [instrMem, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (by decide : fBaseP ≠ fAddr2),
      Function.update_of_ne (by decide : fBaseP ≠ fTmp1),
      Function.update_of_ne (by decide : fBaseP ≠ fAddr1),
      Function.update_of_ne (by decide : fBaseP ≠ fTmp2),
      Function.update_of_ne (by decide : rZero ≠ fAddr2),
      Function.update_of_ne (by decide : rZero ≠ fTmp1),
      Function.update_of_ne (by decide : rZero ≠ fAddr1),
      Function.update_of_ne (by decide : rZero ≠ fTmp2), hBP, hZ, Nat.add_zero]
  have hs12 : instrMem k v target (.natAdd fSortR fBlockEnd rZero) m11 = m12 := by
    simp only [instrMem, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (by decide : fBlockEnd ≠ fSortL),
      Function.update_of_ne (by decide : fBlockEnd ≠ fAddr2),
      Function.update_of_ne (by decide : fBlockEnd ≠ fTmp1),
      Function.update_of_ne (by decide : fBlockEnd ≠ fAddr1),
      Function.update_of_ne (by decide : fBlockEnd ≠ fTmp2),
      Function.update_of_ne (by decide : rZero ≠ fSortL),
      Function.update_of_ne (by decide : rZero ≠ fAddr2),
      Function.update_of_ne (by decide : rZero ≠ fTmp1),
      Function.update_of_ne (by decide : rZero ≠ fAddr1),
      Function.update_of_ne (by decide : rZero ≠ fTmp2), hBE, hZ, Nat.add_zero]
  have heq : mem' = m12 := by
    simp only [mem', isW, execBlock, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  rw [heq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (show x ≠ fSortR by dsimp [fSortR]; omega),
      Function.update_of_ne (show x ≠ fSortL by dsimp [fSortL]; omega),
      Function.update_of_ne (show x ≠ fAddr2 by dsimp [fAddr2]; omega),
      Function.update_of_ne (show x ≠ fTmp1 by dsimp [fTmp1]; omega),
      Function.update_of_ne (show x ≠ fAddr1 by dsimp [fAddr1]; omega),
      Function.update_of_ne (show x ≠ fTmp2 by dsimp [fTmp2]; omega)]
  · intro x hx
    simp only [m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne (show x ≠ fSortR by dsimp [fSortR]; omega),
      Function.update_of_ne (show x ≠ fSortL by dsimp [fSortL]; omega),
      Function.update_of_ne (show x ≠ fAddr2 by dsimp [fAddr2]; omega),
      Function.update_of_ne (show x ≠ fTmp1 by dsimp [fTmp1]; omega),
      Function.update_of_ne (show x ≠ fAddr1 by dsimp [fAddr1]; omega),
      Function.update_of_ne (show x ≠ fTmp2 by dsimp [fTmp2]; omega)]
  · simp only [m12, m11, Mem.putNat, Function.update_of_ne (by decide : fSortL ≠ fSortR), Function.update_self]
  · simp only [m12, Mem.putNat, Function.update_self]
  · intro x hxb
    simp only [m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putReal,
      Function.update_of_ne hxb, Function.update_apply]

lemma progBuildBlocks_spec {big : List Instruction} {off k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off progBuildBlocks) (hpc : s.pc = off)
    (hBase : FiveBase k target (memOf s)) (hPerm : IsIdxPerm k (idxOf (memOf s)))
    (hSortX : RangeSorted v 0 true (idxOf (memOf s)) 0 k) :
    Exec big off progBuildBlocks.len k v target s (GridBuilt k v target) H (130 * k ^ 2 + 10) := by
  let m := cubeCeil k
  let sx := m ^ 2
  have hm_pos : 1 ≤ m := cubeCeil_pos k
  have hsx_pos : 1 ≤ sx := Nat.one_le_pow 2 m hm_pos
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let m0 := memOf s
  let arrX := idxOf m0
  let BlockInv : Mem → Prop := fun mem =>
    FiveBase k target mem ∧
    IsIdxPerm k (idxOf mem) ∧
    (∃ p, mem.natReg fBaseP = p * sx ∧ mem.natReg fPtrX = 100 + 4 * p ∧
      mem.natReg fRowPtrY = 100 + 4 * (p * m) ∧
      (∀ t, min (p * sx) k ≤ t → idxOf mem t = arrX t) ∧
      (∀ p' < p, p' * sx < k →
        mem.realReg (100 + 4 * p') = v (arrX (p' * sx)) 0 ∧
        mem.realReg (100 + 4 * p' + 1) = v (arrX (min ((p' + 1) * sx) k - 1)) 0 ∧
        (∀ i, p' * sx ≤ i → i < min ((p' + 1) * sx) k →
          mem.realReg (100 + 4 * p') ≤ v (idxOf mem i) 0 ∧
          v (idxOf mem i) 0 ≤ mem.realReg (100 + 4 * p' + 1)) ∧
        (∀ q, q < m → p' * sx + q * m < min ((p' + 1) * sx) k →
          ∀ i, p' * sx + q * m ≤ i →
            i < min (p' * sx + (q + 1) * m) (min ((p' + 1) * sx) k) →
            mem.realReg (100 + 4 * (p' * m + q) + 2) ≤ v (idxOf mem i) 1 ∧
            v (idxOf mem i) 1 ≤ mem.realReg (100 + 4 * (p' * m + q) + 3)) ∧
        (∀ q₁ q₂, q₁ < q₂ → q₂ < m → p' * sx + q₂ * m < min ((p' + 1) * sx) k →
          mem.realReg (100 + 4 * (p' * m + q₁) + 3) ≤
            mem.realReg (100 + 4 * (p' * m + q₂) + 2)) ∧
        (∀ q, q < m → p' * sx + q * m < min ((p' + 1) * sx) k →
          RangeSorted v 2 false (idxOf mem)
            (p' * sx + q * m) (min (p' * sx + (q + 1) * m) (min ((p' + 1) * sx) k)))))
  let Φp : Mem → ℕ := fun mem => 130 * (k - min (mem.natReg fBaseP) k) ^ 2
  refine exec_mono (exec_seq (b₂ := 130 * k ^ 2 + 1)
    (exec_block (by rfl) hemb1 hpc (Q := fun mem => BlockInv mem ∧ Φp mem = 130 * k ^ 2) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · have hnat : ∀ x, (execBlock k v target
        [.natConst fBaseP 0, .natConst fPtrX 100, .natConst fRowPtrY 100] m0).natReg x =
        if x = fRowPtrY then 100
        else if x = fPtrX then 100
        else if x = fBaseP then 0 else m0.natReg x := by
      intro x; simp only [execBlock, instrMem, Mem.putNat, Function.update_apply]
    have hidx : idxOf (execBlock k v target
        [.natConst fBaseP 0, .natConst fPtrX 100, .natConst fRowPtrY 100] m0) = arrX := by
      funext t; dsimp only [idxOf, arrX]
      rw [hnat, if_neg (by dsimp [fRowPtrY]; omega), if_neg (by dsimp [fPtrX]; omega),
        if_neg (by dsimp [fBaseP]; omega)]
    refine ⟨⟨fiveBase_of_pres hBase
      (fun x hx => by rw [hnat, if_neg (by dsimp [fRowPtrY]; omega),
        if_neg (by dsimp [fPtrX]; omega), if_neg (by dsimp [fBaseP]; omega)])
      (fun _ _ _ => rfl),
      by rw [hidx]; exact hPerm,
      ⟨0, by rw [hnat]; simp, by rw [hnat]; simp, by rw [hnat]; simp,
        fun t _ => by rw [hidx],
        fun p' hp' => absurd hp' (Nat.not_lt_zero _)⟩⟩, ?_⟩
    dsimp only [Φp]
    rw [hnat, if_neg (by decide), if_neg (by decide), if_pos rfl]
    simp
  · intro s₁ hpc₁ ⟨hBI₁, hΦ₁⟩
    have hwhile := exec_whileNatLT_potential (k := k) (v := v) (target := target) (H := H)
      (Inv := BlockInv) (Φ := Φp) hemb2
      (fun s₂ hpc₂ hBI₂ hlt₂ => by
        rcases hBI₂ with ⟨hB₂, hP₂, p, hBP₂, hPX₂, hRY₂, hout₂, hblks₂⟩
        have hp_lt : p * sx < k := by rw [hBP₂, hB₂.1] at hlt₂; exact hlt₂
        let Lp := p * sx
        let Rp := min ((p + 1) * sx) k
        let len := Rp - Lp
        have hLp_add_sx : Lp + sx = (p + 1) * sx := by dsimp only [Lp]; ring
        have hLp_lt_Rp : Lp < Rp := by dsimp only [Rp, Lp]; omega
        have hlen_pos : 1 ≤ len := by dsimp only [len]; omega
        have hlen_le_A : len ≤ k - Lp := by dsimp only [len, Rp]; omega
        have hRp_le_k : Rp ≤ k := Nat.min_le_right _ _
        have hbody := embeds_whileNatLT_body hemb2
        have hb1 := embeds_seq_left hbody
        have hb2345 := embeds_seq_right hbody
        have hb2 := embeds_seq_left hb2345
        have hb345 := embeds_seq_right hb2345
        have hb3 := embeds_seq_left hb345
        have hb45 := embeds_seq_right hb345
        have hb4 := embeds_seq_left hb45
        have hb5 := embeds_seq_right hb45
        let stepCost := 92 * len ^ 2 + 28
        have hdrop_ineq : 130 * (k - Rp) ^ 2 + stepCost + 2 ≤ 130 * (k - Lp) ^ 2 := by
          have hsq := sq_sub_drop (A := k - Lp) (B := len) hlen_le_A
          have hsub : k - Lp - len = k - Rp := by dsimp only [len, Rp, Lp]; omega
          rw [hsub] at hsq
          have h1 : 30 ≤ 38 * len ^ 2 := by
            have : 1 ≤ len ^ 2 := Nat.one_le_pow 2 len hlen_pos
            omega
          dsimp only [stepCost]
          omega
        have hΦ_eq : Φp (memOf s₂) = 130 * (k - Lp) ^ 2 := by
          dsimp only [Φp, Lp]
          rw [hBP₂, Nat.min_eq_left (le_of_lt hp_lt)]
        refine ⟨stepCost, by rw [hΦ_eq]; omega, ?_⟩
        refine exec_mono (exec_seq (b₂ := 92 * len ^ 2 + 25)
          (progAddMin_spec hb1 hpc₂ (by decide) (by decide) hB₂.2.2.1) ?_)
          (by dsimp only [stepCost]; omega) (fun _ h => h) (fun _ h => h)
        intro s₃ hpc₃ hm₃
        have hBE_val : min ((memOf s₂).natReg fBaseP + (memOf s₂).natReg fSX) ((memOf s₂).natReg rK) = Rp := by
          rw [hBP₂, hB₂.2.2.2.2.2.2.1, hB₂.1]; dsimp only [Rp, sx]; rw [hLp_add_sx]
        rw [hBE_val] at hm₃
        have hB₃ : FiveBase k target (memOf s₃) :=
          fiveBase_of_pres hB₂
            (fun x hx => by simp only [hm₃, Mem.putNat, Function.update_of_ne (show x ≠ fBlockEnd by dsimp [fBlockEnd]; omega)])
            (fun _ _ _ => by rw [hm₃]; rfl)
        have hidx₃ : idxOf (memOf s₃) = idxOf (memOf s₂) := by
          funext t; dsimp only [idxOf]
          simp only [hm₃, Mem.putNat, Function.update_of_ne (show 100 + t ≠ fBlockEnd by dsimp [fBlockEnd]; omega)]
        have hP₃ : IsIdxPerm k (idxOf (memOf s₃)) := by rw [hidx₃]; exact hP₂
        have hBP₃ : (memOf s₃).natReg fBaseP = Lp := by
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fBaseP ≠ fBlockEnd)]; exact hBP₂
        have hBE₃ : (memOf s₃).natReg fBlockEnd = Rp := by
          simp only [hm₃, Mem.putNat, Function.update_self]
        have hPX₃ : (memOf s₃).natReg fPtrX = 100 + 4 * p := by
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fPtrX ≠ fBlockEnd)]; exact hPX₂
        have hRY₃ : (memOf s₃).natReg fRowPtrY = 100 + 4 * (p * m) := by
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fRowPtrY ≠ fBlockEnd)]; exact hRY₂
        refine exec_mono (exec_seq (b₂ := 92 * len ^ 2 + 13)
          (exec_block (by rfl) hb2 hpc₃
            (Q := fun mem =>
              (∀ x < 16, mem.natReg x = (memOf s₃).natReg x) ∧
              (∀ x, 25 ≤ x → mem.natReg x = (memOf s₃).natReg x) ∧
              mem.natReg fSortL = Lp ∧ mem.natReg fSortR = Rp ∧
              (∀ x, x ≠ frBest → mem.realReg x =
                if x = 100 + 4 * p + 1 then v (idxOf (memOf s₃) (Rp - 1)) 0
                else if x = 100 + 4 * p then v (idxOf (memOf s₃) Lp) 0
                else (memOf s₃).realReg x))
            (exec_writeMinMaxX hLp_lt_Rp hRp_le_k hB₃.2.2.1 hB₃.2.2.2.1 hB₃.2.2.2.2.1 hBP₃ hBE₃ hPX₃ hP₃)) ?_)
          (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
        intro s₄ hpc₄ ⟨hlow₄, hhi₄, hSL₄, hSR₄, hreal₄⟩
        have hidx₄ : idxOf (memOf s₄) = idxOf (memOf s₂) := by
          funext t; dsimp only [idxOf]; rw [hhi₄ (100 + t) (by omega)]; exact congrFun hidx₃ t
        have hB₄ : FiveBase k target (memOf s₄) := by
          rcases hB₃ with ⟨hk, hn, hz, ho, hb, hm', hsx', hf4, h4m, hf5, hrz, ht0, ht1, ht2⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hlow₄ rK (by decide)]; exact hk
          · rw [hlow₄ rN (by decide)]; exact hn
          · rw [hlow₄ rZero (by decide)]; exact hz
          · rw [hlow₄ rOne (by decide)]; exact ho
          · rw [hlow₄ rBase (by decide)]; exact hb
          · rw [hlow₄ fM (by decide)]; exact hm'
          · rw [hlow₄ fSX (by decide)]; exact hsx'
          · rw [hlow₄ fFour (by decide)]; exact hf4
          · rw [hlow₄ fFourM (by decide)]; exact h4m
          · rw [hlow₄ fFive (by decide)]; exact hf5
          · rw [hreal₄ rrZero (by decide), if_neg (by dsimp [rrZero]; omega), if_neg (by dsimp [rrZero]; omega)]; exact hrz
          · rw [hreal₄ frT0 (by decide), if_neg (by dsimp [frT0]; omega), if_neg (by dsimp [frT0]; omega)]; exact ht0
          · rw [hreal₄ frT1 (by decide), if_neg (by dsimp [frT1]; omega), if_neg (by dsimp [frT1]; omega)]; exact ht1
          · rw [hreal₄ frT2 (by decide), if_neg (by dsimp [frT2]; omega), if_neg (by dsimp [frT2]; omega)]; exact ht2
        have hsort := progSortRange_spec (v := v) (target := target) (H := H) (L := Lp) (R := Rp) 1 true hb3 hpc₄
          (le_of_lt hLp_lt_Rp) hRp_le_k hB₄.1 hB₄.2.2.1 hB₄.2.2.2.1 hB₄.2.2.2.2.1
          hB₄.2.2.2.2.2.2.2.2.2.2.1 hSL₄ hSR₄ (by rw [hidx₄]; exact hP₂)
        refine exec_mono (exec_seq (b₂ := 60 * len ^ 2 + 8) hsort ?_)
          (by dsimp only [len]; omega) (fun _ h => h) (fun _ h => h)
        intro s₅ hpc₅ ⟨hlow₅, hmid₅, hout₅, hreal₅, hperm₅, hcl₅, hsorted₅⟩
        have hB₅ : FiveBase k target (memOf s₅) := fiveBase_of_pres hB₄ hlow₅ hreal₅
        have hBP₅ : (memOf s₅).natReg fBaseP = Lp := by
          rw [hmid₅ fBaseP (by decide) (by decide), hhi₄ fBaseP (by decide)]; exact hBP₃
        have hBE₅ : (memOf s₅).natReg fBlockEnd = Rp := by
          rw [hmid₅ fBlockEnd (by decide) (by decide), hhi₄ fBlockEnd (by decide)]; exact hBE₃
        have hPX₅ : (memOf s₅).natReg fPtrX = 100 + 4 * p := by
          rw [hmid₅ fPtrX (by decide) (by decide), hhi₄ fPtrX (by decide)]; exact hPX₃
        have hRY₅ : (memOf s₅).natReg fRowPtrY = 100 + 4 * (p * m) := by
          rw [hmid₅ fRowPtrY (by decide) (by decide), hhi₄ fRowPtrY (by decide)]; exact hRY₃
        have hcells_run := progBuildCells_spec (H := H) (p := p) hb4 hpc₅ hB₅ hperm₅ hp_lt
          hBP₅ hBE₅ hPX₅ hRY₅ hsorted₅
        refine exec_mono (exec_seq (b₂ := 3) hcells_run ?_) (by dsimp only [len, Rp, Lp, sx, m]; omega) (fun _ h => h) (fun _ h => h)
        intro s₆ hpc₆ ⟨hB₆, hP₆, hBP₆, hBE₆, hPX₆, hRY₆, hout₆, hcl₆, hreal₆, hYbound₆, hYmono₆, hZsort₆⟩
        refine exec_block (by rfl) hb5 hpc₆ ?_
        have h1 : instrMem k v target (.natAdd fBaseP fBaseP fSX) (memOf s₆) =
            (memOf s₆).putNat fBaseP ((p + 1) * sx) := by
          simp only [instrMem, hBP₆, hB₆.2.2.2.2.2.2.1]
          congr 1
        have h2 : instrMem k v target (.natAdd fPtrX fPtrX fFour)
            ((memOf s₆).putNat fBaseP ((p + 1) * sx)) =
            ((memOf s₆).putNat fBaseP ((p + 1) * sx)).putNat fPtrX (100 + 4 * (p + 1)) := by
          simp only [instrMem, Mem.putNat, Function.update_of_ne (by decide : fPtrX ≠ fBaseP),
            Function.update_of_ne (by decide : fFour ≠ fBaseP), hPX₆, hB₆.2.2.2.2.2.2.2.1]
          congr 1
        have h3 : instrMem k v target (.natAdd fRowPtrY fRowPtrY fFourM)
            (((memOf s₆).putNat fBaseP ((p + 1) * sx)).putNat fPtrX (100 + 4 * (p + 1))) =
            ((((memOf s₆).putNat fBaseP ((p + 1) * sx)).putNat fPtrX (100 + 4 * (p + 1))).putNat
              fRowPtrY (100 + 4 * ((p + 1) * m))) := by
          simp only [instrMem, Mem.putNat,
            Function.update_of_ne (by decide : fRowPtrY ≠ fPtrX),
            Function.update_of_ne (by decide : fRowPtrY ≠ fBaseP),
            Function.update_of_ne (by decide : fFourM ≠ fPtrX),
            Function.update_of_ne (by decide : fFourM ≠ fBaseP),
            hRY₆, hB₆.2.2.2.2.2.2.2.2.1]
          have heq : 100 + 4 * (p * cubeCeil k) + 4 * cubeCeil k = 100 + 4 * ((p + 1) * cubeCeil k) := by ring
          dsimp only [m]; rw [heq]
        let m7 := execBlock k v target
          [.natAdd fBaseP fBaseP fSX, .natAdd fPtrX fPtrX fFour, .natAdd fRowPtrY fRowPtrY fFourM] (memOf s₆)
        have hnat₇ : ∀ x, m7.natReg x =
            if x = fRowPtrY then 100 + 4 * ((p + 1) * m)
            else if x = fPtrX then 100 + 4 * (p + 1)
            else if x = fBaseP then (p + 1) * sx
            else (memOf s₆).natReg x := by
          intro x; simp only [m7, execBlock, h1, h2, h3]; simp only [Mem.putNat, Function.update_apply]
        have hreal₇ : m7.realReg = (memOf s₆).realReg := by simp only [m7, execBlock, h1, h2, h3]; rfl
        have hidx₇ : idxOf m7 = idxOf (memOf s₆) := by
          funext t; dsimp only [idxOf]
          rw [hnat₇, if_neg (by dsimp [fRowPtrY]; omega), if_neg (by dsimp [fPtrX]; omega),
            if_neg (by dsimp [fBaseP]; omega)]
        have harrX_Lp : idxOf (memOf s₂) Lp = arrX Lp := hout₂ Lp (by dsimp only [Lp]; omega)
        have harrX_Rp1 : idxOf (memOf s₂) (Rp - 1) = arrX (Rp - 1) :=
          hout₂ (Rp - 1) (by dsimp only [Rp, Lp]; omega)
        have hminX_val : m7.realReg (100 + 4 * p) = v (arrX Lp) 0 := by
          rw [hreal₇, hreal₆ _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega)
            (fun q _ => ⟨by omega, by omega⟩),
            hreal₅ _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega),
            hreal₄ _ (by dsimp [frBest]; omega), if_neg (by omega), if_pos rfl, hidx₃, harrX_Lp]
        have hmaxX_val : m7.realReg (100 + 4 * p + 1) = v (arrX (Rp - 1)) 0 := by
          rw [hreal₇, hreal₆ _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega)
            (fun q _ => ⟨by omega, by omega⟩),
            hreal₅ _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega),
            hreal₄ _ (by dsimp [frBest]; omega), if_pos rfl, hidx₃, harrX_Rp1]
        refine ⟨⟨fiveBase_of_pres hB₆
          (fun x hx => by rw [hnat₇, if_neg (by dsimp [fRowPtrY]; omega),
            if_neg (by dsimp [fPtrX]; omega), if_neg (by dsimp [fBaseP]; omega)])
          (fun _ _ _ => by rw [hreal₇]),
          by rw [hidx₇]; exact hP₆,
          ⟨p + 1, by rw [hnat₇]; simp, by rw [hnat₇]; simp, by rw [hnat₇]; simp, ?_, ?_⟩⟩, ?_⟩
        · intro t ht
          rw [hidx₇, hout₆ t (Or.inr ht), hout₅ t (Or.inr ht), hidx₄]
          exact hout₂ t (by have : p * sx ≤ (p + 1) * sx := Nat.mul_le_mul_right sx (by omega); omega)
        · intro p' hp' hlt'
          by_cases hpeq : p' = p
          · subst hpeq
            refine ⟨hminX_val, hmaxX_val, ?_, ?_, ?_, ?_⟩
            · intro i hi1 hi2
              rw [hminX_val, hmaxX_val, hidx₇]
              rcases hcl₆ i hi1 hi2 with ⟨t₁, ht₁1, ht₁2, ht₁eq⟩
              rw [ht₁eq]
              rcases hcl₅ t₁ ht₁1 ht₁2 with ⟨t₂, ht₂1, ht₂2, ht₂eq⟩
              rw [ht₂eq, hidx₄, hout₂ t₂ (by dsimp only [Lp] at ht₂1; omega)]
              exact ⟨hSortX Lp t₂ (Nat.zero_le _) ht₂1 (by omega),
                     hSortX t₂ (Rp - 1) (Nat.zero_le _) (by omega) (by omega)⟩
            · intro q hqm hqlt i hi1 hi2
              rw [hreal₇, hidx₇]; exact hYbound₆ q hqm hqlt i hi1 hi2
            · intro q₁ q₂ h12 hq2 hqlt
              rw [hreal₇]; exact hYmono₆ q₁ q₂ h12 hq2 hqlt
            · intro q hqm hqlt
              rw [hidx₇]; exact hZsort₆ q hqm hqlt
          · have hp'_lt : p' < p := by omega
            have hprev := hblks₂ p' hp'_lt hlt'
            have hblk_idx : ∀ i, p' * sx ≤ i → i < min ((p' + 1) * sx) k →
                idxOf m7 i = idxOf (memOf s₂) i := by
              intro i hi1 hi2
              have hlt_Lp : i < Lp := by
                have : (p' + 1) * sx ≤ p * sx := Nat.mul_le_mul_right sx (by omega)
                dsimp only [Lp]; omega
              rw [hidx₇, hout₆ i (Or.inl hlt_Lp), hout₅ i (Or.inl hlt_Lp), hidx₄]
            have hpres_r : ∀ x, x ≠ frBest → x ≠ frCur →
                x ≠ 100 + 4 * p → x ≠ 100 + 4 * p + 1 →
                (∀ q < m, x ≠ 100 + 4 * (p * m + q) + 2 ∧ x ≠ 100 + 4 * (p * m + q) + 3) →
                m7.realReg x = (memOf s₂).realReg x := by
              intro x hx1 hx2 hnx0 hnx1 hny
              rw [hreal₇, hreal₆ x hx1 hx2 hny, hreal₅ x hx1 hx2, hreal₄ x hx1,
                if_neg hnx1, if_neg hnx0, hm₃]; rfl
            have hrX0 : m7.realReg (100 + 4 * p') = (memOf s₂).realReg (100 + 4 * p') :=
              hpres_r _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega)
                (by omega) (by omega) (fun q _ => ⟨by omega, by omega⟩)
            have hrX1 : m7.realReg (100 + 4 * p' + 1) = (memOf s₂).realReg (100 + 4 * p' + 1) :=
              hpres_r _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega)
                (by omega) (by omega) (fun q _ => ⟨by omega, by omega⟩)
            have hrY2 : ∀ q < m, m7.realReg (100 + 4 * (p' * m + q) + 2) =
                (memOf s₂).realReg (100 + 4 * (p' * m + q) + 2) := by
              intro q hqm
              refine hpres_r _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega)
                (by omega) (by omega) (fun q₂ _ => ?_)
              have hne_c : p' * m + q ≠ p * m + q₂ := by
                have : (p' + 1) * m ≤ p * m := Nat.mul_le_mul_right m (by omega)
                have : p' * m + m = (p' + 1) * m := by ring
                omega
              exact ⟨by omega, by omega⟩
            have hrY3 : ∀ q < m, m7.realReg (100 + 4 * (p' * m + q) + 3) =
                (memOf s₂).realReg (100 + 4 * (p' * m + q) + 3) := by
              intro q hqm
              refine hpres_r _ (by dsimp [frBest]; omega) (by dsimp [frCur]; omega)
                (by omega) (by omega) (fun q₂ _ => ?_)
              have hne_c : p' * m + q ≠ p * m + q₂ := by
                have : (p' + 1) * m ≤ p * m := Nat.mul_le_mul_right m (by omega)
                have : p' * m + m = (p' + 1) * m := by ring
                omega
              exact ⟨by omega, by omega⟩
            refine ⟨by rw [hrX0]; exact hprev.1, by rw [hrX1]; exact hprev.2.1, ?_, ?_, ?_, ?_⟩
            · intro i hi1 hi2
              rw [hrX0, hrX1, hblk_idx i hi1 hi2]
              exact hprev.2.2.1 i hi1 hi2
            · intro q hqm hqlt i hi1 hi2
              rw [hrY2 q hqm, hrY3 q hqm, hblk_idx i (by omega) (by omega)]
              exact hprev.2.2.2.1 q hqm hqlt i hi1 hi2
            · intro q₁ q₂ h12 hq2 hqlt
              rw [hrY3 q₁ (by omega), hrY2 q₂ hq2]
              exact hprev.2.2.2.2.1 q₁ q₂ h12 hq2 hqlt
            · intro q hqm hqlt a b ha hab hb
              rw [hblk_idx a (by omega) (by omega), hblk_idx b (by omega) (by omega)]
              exact hprev.2.2.2.2.2 q hqm hqlt a b ha hab hb
        · rw [hΦ_eq]
          dsimp only [Φp]
          rw [hnat₇, if_neg (by decide), if_neg (by decide), if_pos rfl]
          exact hdrop_ineq)
      (Φp (memOf s₁)) s₁ hpc₁ hBI₁ le_rfl
    rw [hΦ₁] at hwhile
    refine exec_mono hwhile le_rfl ?_ (fun _ h => h)
    intro mem ⟨⟨hB, hP, p, hBP', _, _, _, hblks⟩, hge, _⟩
    have hdone_p : k ≤ p * sx := by rw [hBP', hB.1] at hge; exact hge
    have hp_lt_of : ∀ p', p' * sx < k → p' < p := by
      intro p' hlt'
      by_contra hge'
      have : p * sx ≤ p' * sx := Nat.mul_le_mul_right sx (by omega)
      omega
    refine ⟨hB, hP, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hlt'; exact (hblks p' (hp_lt_of p' hlt') hlt').2.2.1
    · intro p₁ p₂ h12 hlt2
      have hlt2' : p₂ * sx < k := hlt2
      have hlt1 : p₁ * sx < k := by
        have : p₁ * sx ≤ p₂ * sx := Nat.mul_le_mul_right sx (by omega)
        omega
      rw [(hblks p₁ (hp_lt_of p₁ hlt1) hlt1).2.1, (hblks p₂ (hp_lt_of p₂ hlt2') hlt2').1]
      have hidx_le : min ((p₁ + 1) * sx) k - 1 ≤ p₂ * sx := by
        have : (p₁ + 1) * sx ≤ p₂ * sx := Nat.mul_le_mul_right sx (by omega)
        omega
      exact hSortX _ _ (Nat.zero_le _) hidx_le hlt2'
    · intro p' hlt'; exact (hblks p' (hp_lt_of p' hlt') hlt').2.2.2.1
    · intro p' hlt'; exact (hblks p' (hp_lt_of p' hlt') hlt').2.2.2.2.1
    · intro p' hlt'; exact (hblks p' (hp_lt_of p' hlt') hlt').2.2.2.2.2

/-! ## Complete Preprocessing Program `progGridBuild` (`O(k^2)` steps) -/

def progGridBuild : Prog :=
  .seq progCubeRoot (.seq progInitIdx (.seq progSortX progBuildBlocks))

lemma progGridBuild_spec {big : List Instruction} {off k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off progGridBuild) (hpc : s.pc = off)
    (hK : (memOf s).natReg rK = k) (hN : (memOf s).natReg rN = 5)
    (hZ : (memOf s).natReg rZero = 0) (hRZ : (memOf s).realReg rrZero = 0) :
    Exec big off progGridBuild.len k v target s (GridBuilt k v target) H (180 * (k + 1) ^ 2 + 50) := by
  have hemb1 := embeds_seq_left hemb
  have hemb234 := embeds_seq_right hemb
  have hemb2 := embeds_seq_left hemb234
  have hemb34 := embeds_seq_right hemb234
  have hemb3 := embeds_seq_left hemb34
  have hemb4 := embeds_seq_right hemb34
  have hbound : (8 * k + 20) + ((5 * k + 5) + ((32 * k ^ 2 + 10) + (130 * k ^ 2 + 10))) ≤
      180 * (k + 1) ^ 2 + 50 := by
    have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega
  refine exec_mono ?_ hbound (fun _ h => h) (fun _ h => h)
  refine exec_seq (progCubeRoot_spec hemb1 hpc hK hN hZ hRZ) ?_
  intro s₁ hpc₁ hB₁
  refine exec_seq (progInitIdx_spec hemb2 hpc₁ hB₁) ?_
  intro s₂ hpc₂ ⟨hB₂, hP₂⟩
  refine exec_seq (progSortX_spec hemb3 hpc₂ hB₂ hP₂) ?_
  intro s₃ hpc₃ ⟨hB₃, hP₃, hSX₃⟩
  exact progBuildBlocks_spec hemb4 hpc₃ hB₃ hP₃ hSX₃

/-! ## Grid Preservation, Top-5 Pigeonhole, and Candidate Filtering -/

lemma gridBuilt_of_pres {k : ℕ} {v : ℕ → Vector} {target : Vector} {m1 m2 : Mem}
    (hG : GridBuilt k v target m1)
    (hnat : ∀ x, x < 16 ∨ 100 ≤ x → m2.natReg x = m1.natReg x)
    (hreal : ∀ x, x < 6 ∨ 100 ≤ x → m2.realReg x = m1.realReg x) :
    GridBuilt k v target m2 := by
  rcases hG with ⟨hB, hP, hXbound, hXmono, hYbound, hYmono, hZsort⟩
  have hidx : idxOf m2 = idxOf m1 := by
    funext t; dsimp only [idxOf]; exact hnat (100 + t) (Or.inr (by omega))
  have hB2 : FiveBase k target m2 := by
    rcases hB with ⟨hk, hn, hz, ho, hb, hm, hsx, hf4, h4m, hf5, hrz, ht0, ht1, ht2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnat rK (Or.inl (by decide))]; exact hk
    · rw [hnat rN (Or.inl (by decide))]; exact hn
    · rw [hnat rZero (Or.inl (by decide))]; exact hz
    · rw [hnat rOne (Or.inl (by decide))]; exact ho
    · rw [hnat rBase (Or.inl (by decide))]; exact hb
    · rw [hnat fM (Or.inl (by decide))]; exact hm
    · rw [hnat fSX (Or.inl (by decide))]; exact hsx
    · rw [hnat fFour (Or.inl (by decide))]; exact hf4
    · rw [hnat fFourM (Or.inl (by decide))]; exact h4m
    · rw [hnat fFive (Or.inl (by decide))]; exact hf5
    · rw [hreal rrZero (Or.inl (by decide))]; exact hrz
    · rw [hreal frT0 (Or.inl (by decide))]; exact ht0
    · rw [hreal frT1 (Or.inl (by decide))]; exact ht1
    · rw [hreal frT2 (Or.inl (by decide))]; exact ht2
  refine ⟨hB2, by rw [hidx]; exact hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp i hi1 hi2
    rw [hreal _ (Or.inr (by omega)), hreal _ (Or.inr (by omega)), hidx]
    exact hXbound p hp i hi1 hi2
  · intro p₁ p₂ h12 hp2
    rw [hreal _ (Or.inr (by omega)), hreal _ (Or.inr (by omega))]
    exact hXmono p₁ p₂ h12 hp2
  · intro p hp q hqm hqlt i hi1 hi2
    rw [hreal _ (Or.inr (by omega)), hreal _ (Or.inr (by omega)), hidx]
    exact hYbound p hp q hqm hqlt i hi1 hi2
  · intro p hp q₁ q₂ h12 hq2 hqlt
    rw [hreal _ (Or.inr (by omega)), hreal _ (Or.inr (by omega))]
    exact hYmono p hp q₁ q₂ h12 hq2 hqlt
  · intro p hp q hqm hqlt
    rw [hidx]
    exact hZsort p hp q hqm hqlt

lemma pigeonhole_five_in_four {a b c d : ℕ} {f : Fin 5 → ℕ}
    (hinj : Function.Injective f)
    (hmem : ∀ t : Fin 5, f t = a ∨ f t = b ∨ f t = c ∨ f t = d) : False := by
  have hsub : Finset.image f Finset.univ ⊆ {a, b, c, d} := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    rcases hmem t with h | h | h | h <;> simp [h]
  have hcard1 : (Finset.image f Finset.univ).card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard2 : ({a, b, c, d} : Finset ℕ).card ≤ 4 := by
    calc ({a, b, c, d} : Finset ℕ).card
        ≤ ({b, c, d} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, d} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({d} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  have hle := Finset.card_le_card hsub
  omega

/-- Candidate `e` cannot extend `(a, b, c, d)` to a valid 5-tuple. -/
def NoValidFifth (v : ℕ → Vector) (target : Vector) (a b c d e : ℕ) : Prop :=
  e = a ∨ e = b ∨ e = c ∨ e = d ∨
    ¬ ∀ ax : Fin 3, target ax ≤ v a ax + v b ax + v c ax + v d ax + v e ax

lemma full_cell_top5_sufficient {k Lq Rq a b c d : ℕ} {v : ℕ → Vector} {target : Vector}
    {arr : ℕ → ℕ} (hPerm : IsIdxPerm k arr) (hRq : Rq ≤ k)
    (hZsort : RangeSorted v 2 false arr Lq Rq)
    (hxy : ∀ i, Lq ≤ i → i < Rq →
      target 0 - v a 0 - v b 0 - v c 0 - v d 0 ≤ v (arr i) 0 ∧
      target 1 - v a 1 - v b 1 - v c 1 - v d 1 ≤ v (arr i) 1)
    (htop5 : ∀ i, Lq ≤ i → i < min (Lq + 5) Rq → NoValidFifth v target a b c d (arr i)) :
    ∀ j, Lq ≤ j → j < Rq → NoValidFifth v target a b c d (arr j) := by
  intro j hj1 hj2
  by_cases hj5 : j < Lq + 5
  · exact htop5 j hj1 (by omega)
  · by_contra hnot
    have hnea : arr j ≠ a := fun h => hnot (Or.inl h)
    have hneb : arr j ≠ b := fun h => hnot (Or.inr (Or.inl h))
    have hnec : arr j ≠ c := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
    have hned : arr j ≠ d := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hsumj : ∀ ax : Fin 3, target ax ≤ v a ax + v b ax + v c ax + v d ax + v (arr j) ax := by
      by_contra hns
      exact hnot (Or.inr (Or.inr (Or.inr (Or.inr hns))))
    let f : Fin 5 → ℕ := fun t => arr (Lq + t.val)
    have hfinj : Function.Injective f := by
      intro t1 t2 ht
      have h1 : Lq + t1.val < k := by omega
      have h2 : Lq + t2.val < k := by omega
      have heq := hPerm.2 (Lq + t1.val) h1 (Lq + t2.val) h2 ht
      exact Fin.ext (by omega)
    have hfmem : ∀ t : Fin 5, f t = a ∨ f t = b ∨ f t = c ∨ f t = d := by
      intro t
      have ht_lt : Lq + t.val < min (Lq + 5) Rq := by omega
      have hnv := htop5 (Lq + t.val) (by omega) ht_lt
      rcases hnv with h | h | h | h | hns
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exfalso
        apply hns
        apply fin3_forall
        · have h0 := (hxy (Lq + t.val) (by omega) (by omega)).1
          linarith
        · have h1 := (hxy (Lq + t.val) (by omega) (by omega)).2
          linarith
        · have hz_le : v (arr j) 2 ≤ v (arr (Lq + t.val)) 2 :=
            hZsort (Lq + t.val) j (by omega) (by omega) hj2
          have hz_j := hsumj 2
          linarith
    exact pigeonhole_five_in_four hfinj hfmem

/-! ## Subprogram 1: Output `(a, b, c, d, e)` and Accept (`10` steps) -/

def progAcceptFive : Prog :=
  .seq (Prog.block [
    .natConst fOutIdx 0, .output fOutIdx fA,
    .natConst fOutIdx 1, .output fOutIdx fB,
    .natConst fOutIdx 2, .output fOutIdx fC,
    .natConst fOutIdx 3, .output fOutIdx fD,
    .natConst fOutIdx 4, .output fOutIdx fE
  ]) .accept

lemma progAcceptFive_spec {big : List Instruction} {off k a b c d e : ℕ}
    {v : ℕ → Vector} {target : Vector} {s : State} {Q : Mem → Prop}
    (hemb : Embeds big off progAcceptFive) (hpc : s.pc = off)
    (hA : (memOf s).natReg fA = a) (hB : (memOf s).natReg fB = b)
    (hC : (memOf s).natReg fC = c) (hD : (memOf s).natReg fD = d)
    (hE : (memOf s).natReg fE = e)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdk : d < k) (hek : e < k)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hsum : ∀ ax : Fin 3, target ax ≤ v a ax + v b ax + v c ax + v d ax + v e ax) :
    Exec big off progAcceptFive.len k v target s Q (CorrectAnswer big k 5 v target) 10 := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  refine exec_mono (exec_seq (b₂ := 0) (exec_block (by rfl) hemb1 hpc
    (Q := fun mem =>
      mem.result 0 = a ∧ mem.result 1 = b ∧ mem.result 2 = c ∧
      mem.result 3 = d ∧ mem.result 4 = e) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · set m0 := memOf s
    set m1 := m0.putNat fOutIdx 0
    set m2 := m1.putResult 0 a
    set m3 := m2.putNat fOutIdx 1
    set m4 := m3.putResult 1 b
    set m5 := m4.putNat fOutIdx 2
    set m6 := m5.putResult 2 c
    set m7 := m6.putNat fOutIdx 3
    set m8 := m7.putResult 3 d
    set m9 := m8.putNat fOutIdx 4
    set m10 := m9.putResult 4 e
    have hs1 : instrMem k v target (.natConst fOutIdx 0) m0 = m1 := rfl
    have hs2 : instrMem k v target (.output fOutIdx fA) m1 = m2 := by
      simp only [instrMem, m2, m1, Mem.putNat, Function.update_self,
        Function.update_of_ne (by decide : fA ≠ fOutIdx), m0, hA]
    have hs3 : instrMem k v target (.natConst fOutIdx 1) m2 = m3 := rfl
    have hs4 : instrMem k v target (.output fOutIdx fB) m3 = m4 := by
      simp only [instrMem, m4, m3, m2, m1, Mem.putNat, Mem.putResult, Function.update_self,
        Function.update_of_ne (by decide : fB ≠ fOutIdx), m0, hB]
    have hs5 : instrMem k v target (.natConst fOutIdx 2) m4 = m5 := rfl
    have hs6 : instrMem k v target (.output fOutIdx fC) m5 = m6 := by
      simp only [instrMem, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putResult, Function.update_self,
        Function.update_of_ne (by decide : fC ≠ fOutIdx), m0, hC]
    have hs7 : instrMem k v target (.natConst fOutIdx 3) m6 = m7 := rfl
    have hs8 : instrMem k v target (.output fOutIdx fD) m7 = m8 := by
      simp only [instrMem, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putResult, Function.update_self,
        Function.update_of_ne (by decide : fD ≠ fOutIdx), m0, hD]
    have hs9 : instrMem k v target (.natConst fOutIdx 4) m8 = m9 := rfl
    have hs10 : instrMem k v target (.output fOutIdx fE) m9 = m10 := by
      simp only [instrMem, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putResult,
        Function.update_self, Function.update_of_ne (by decide : fE ≠ fOutIdx), m0, hE]
    have hblk : execBlock k v target [
      .natConst fOutIdx 0, .output fOutIdx fA,
      .natConst fOutIdx 1, .output fOutIdx fB,
      .natConst fOutIdx 2, .output fOutIdx fC,
      .natConst fOutIdx 3, .output fOutIdx fD,
      .natConst fOutIdx 4, .output fOutIdx fE] m0 = m10 := by
      simp only [execBlock, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]
    rw [hblk]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Mem.putNat, Mem.putResult,
        Function.update_apply] <;> simp
  · intro s₁ hpc₁ ⟨hr0, hr1, hr2, hr3, hr4⟩
    refine exec_accept hemb2 hpc₁ ?_
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · intro i
      fin_cases i <;> simp_all <;> omega
    · intro ax
      rw [Fin.sum_univ_five]
      have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
      have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, hr0, hr1, hr2, hr3, hr4]
      exact hsum ax

/-! ## Subprogram 2: Check One Candidate `e` Against `(a, b, c, d)` (`≤ 35` steps) -/

def progCheckCand : Prog :=
  Prog.ifNatEq fE fA .empty
    (Prog.ifNatEq fE fB .empty
      (Prog.ifNatEq fE fC .empty
        (Prog.ifNatEq fE fD .empty
          (.seq (Prog.block [
            .readPoint frTmp0 fE 0,
            .readPoint frTmp1 fE 1,
            .readPoint frTmp2 fE 2
          ])
          (.ifRealLE frR0 frTmp0
            (.ifRealLE frR1 frTmp1
              (.ifRealLE frR2 frTmp2 progAcceptFive .empty)
              .empty)
            .empty)))))

lemma progCheckCand_spec {big : List Instruction} {off k a b c d e : ℕ}
    {v : ℕ → Vector} {target : Vector} {s : State}
    (hemb : Embeds big off progCheckCand) (hpc : s.pc = off)
    (hA : (memOf s).natReg fA = a) (hB : (memOf s).natReg fB = b)
    (hC : (memOf s).natReg fC = c) (hD : (memOf s).natReg fD = d)
    (hE : (memOf s).natReg fE = e)
    (hR0 : (memOf s).realReg frR0 = target 0 - v a 0 - v b 0 - v c 0 - v d 0)
    (hR1 : (memOf s).realReg frR1 = target 1 - v a 1 - v b 1 - v c 1 - v d 1)
    (hR2 : (memOf s).realReg frR2 = target 2 - v a 2 - v b 2 - v c 2 - v d 2)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdk : d < k) (hek : e < k) :
    Exec big off progCheckCand.len k v target s
      (fun mem =>
        mem.natReg = (memOf s).natReg ∧
        (∀ x, x < 9 ∨ 12 ≤ x → mem.realReg x = (memOf s).realReg x) ∧
        NoValidFifth v target a b c d e)
      (CorrectAnswer big k 5 v target) 35 := by
  let Qout : Mem → Prop := fun mem =>
    mem.natReg = (memOf s).natReg ∧
    (∀ x, x < 9 ∨ 12 ≤ x → mem.realReg x = (memOf s).realReg x) ∧
    NoValidFifth v target a b c d e
  refine exec_mono (exec_ifNatEq hemb hpc (bThen := 0) (bElse := 32)
    (fun heq s₁ hpc₁ hm₁ => exec_empty hpc₁ ⟨by rw [hm₁], fun _ _ => by rw [hm₁],
      Or.inl (by rw [hE, hA] at heq; exact heq)⟩)
    (fun hne1 off1 s₁ hemb1 hpc₁ hm₁ => by
      have hea : e ≠ a := by rw [hE, hA] at hne1; exact hne1
      refine exec_mono (exec_ifNatEq hemb1 hpc₁ (bThen := 0) (bElse := 29)
        (fun heq s₂ hpc₂ hm₂ => exec_empty hpc₂ ⟨by rw [hm₂, hm₁], fun _ _ => by rw [hm₂, hm₁],
          Or.inr (Or.inl (by rw [hm₁, hE, hB] at heq; exact heq))⟩)
        (fun hne2 off2 s₂ hemb2 hpc₂ hm₂ => by
          have heb : e ≠ b := by rw [hm₁, hE, hB] at hne2; exact hne2
          refine exec_mono (exec_ifNatEq hemb2 hpc₂ (bThen := 0) (bElse := 26)
            (fun heq s₃ hpc₃ hm₃ => exec_empty hpc₃ ⟨by rw [hm₃, hm₂, hm₁],
              fun _ _ => by rw [hm₃, hm₂, hm₁],
              Or.inr (Or.inr (Or.inl (by rw [hm₂, hm₁, hE, hC] at heq; exact heq)))⟩)
            (fun hne3 off3 s₃ hemb3 hpc₃ hm₃ => by
              have hec : e ≠ c := by rw [hm₂, hm₁, hE, hC] at hne3; exact hne3
              refine exec_mono (exec_ifNatEq hemb3 hpc₃ (bThen := 0) (bElse := 23)
                (fun heq s₄ hpc₄ hm₄ => exec_empty hpc₄ ⟨by rw [hm₄, hm₃, hm₂, hm₁],
                  fun _ _ => by rw [hm₄, hm₃, hm₂, hm₁],
                  Or.inr (Or.inr (Or.inr (Or.inl (by rw [hm₃, hm₂, hm₁, hE, hD] at heq; exact heq))))⟩)
                (fun hne4 off4 s₄ hemb4 hpc₄ hm₄ => by
                  have hed : e ≠ d := by rw [hm₃, hm₂, hm₁, hE, hD] at hne4; exact hne4
                  have hms4 : memOf s₄ = memOf s := hm₄.trans (hm₃.trans (hm₂.trans hm₁))
                  have hseq1 := embeds_seq_left hemb4
                  have hseq2 := embeds_seq_right hemb4
                  refine exec_mono (exec_seq (b₂ := 20) (exec_block (by rfl) hseq1 hpc₄
                    (Q := fun mem =>
                      mem.natReg = (memOf s).natReg ∧
                      (∀ x, x < 9 ∨ 12 ≤ x → mem.realReg x = (memOf s).realReg x) ∧
                      mem.realReg frTmp0 = v e 0 ∧
                      mem.realReg frTmp1 = v e 1 ∧
                      mem.realReg frTmp2 = v e 2) ?_) ?_)
                    (by simp only [List.length_cons, List.length_nil]; omega)
                    (fun _ h => h) (fun _ h => h)
                  · set m0 := memOf s₄
                    have hE4 : m0.natReg fE = e := by rw [show m0 = memOf s from hms4]; exact hE
                    set m1 := m0.putReal frTmp0 (v e 0)
                    set m2 := m1.putReal frTmp1 (v e 1)
                    set m3 := m2.putReal frTmp2 (v e 2)
                    have hs1 : instrMem k v target (.readPoint frTmp0 fE 0) m0 = m1 := by
                      simp only [instrMem, hE4, if_pos hek, m1]
                    have hs2 : instrMem k v target (.readPoint frTmp1 fE 1) m1 = m2 := by
                      simp only [instrMem, m1, Mem.putReal, hE4, if_pos hek, m2]
                    have hs3 : instrMem k v target (.readPoint frTmp2 fE 2) m2 = m3 := by
                      simp only [instrMem, m2, m1, Mem.putReal, hE4, if_pos hek, m3]
                    have hblk : execBlock k v target
                        [.readPoint frTmp0 fE 0, .readPoint frTmp1 fE 1, .readPoint frTmp2 fE 2] m0 = m3 := by
                      simp only [execBlock, hs1, hs2, hs3]
                    rw [hblk]
                    refine ⟨by simp only [m3, m2, m1, Mem.putReal, m0, hms4], ?_, ?_, ?_, ?_⟩
                    · intro x hx
                      simp only [m3, m2, m1, Mem.putReal,
                        Function.update_of_ne (show x ≠ frTmp2 by dsimp [frTmp2]; omega),
                        Function.update_of_ne (show x ≠ frTmp1 by dsimp [frTmp1]; omega),
                        Function.update_of_ne (show x ≠ frTmp0 by dsimp [frTmp0]; omega), m0, hms4]
                    · simp only [m3, m2, m1, Mem.putReal,
                        Function.update_of_ne (by decide : frTmp0 ≠ frTmp2),
                        Function.update_of_ne (by decide : frTmp0 ≠ frTmp1), Function.update_self]
                    · simp only [m3, m2, m1, Mem.putReal,
                        Function.update_of_ne (by decide : frTmp1 ≠ frTmp2), Function.update_self]
                    · simp only [m3, Mem.putReal, Function.update_self]
                  · intro s₅ hpc₅ ⟨hnat₅, hreal₅, ht0, ht1, ht2⟩
                    have hR0' : (memOf s₅).realReg frR0 = target 0 - v a 0 - v b 0 - v c 0 - v d 0 := by
                      rw [hreal₅ frR0 (Or.inl (by decide))]; exact hR0
                    have hR1' : (memOf s₅).realReg frR1 = target 1 - v a 1 - v b 1 - v c 1 - v d 1 := by
                      rw [hreal₅ frR1 (Or.inl (by decide))]; exact hR1
                    have hR2' : (memOf s₅).realReg frR2 = target 2 - v a 2 - v b 2 - v c 2 - v d 2 := by
                      rw [hreal₅ frR2 (Or.inl (by decide))]; exact hR2
                    refine exec_mono (exec_ifRealLE hseq2 hpc₅ (b₁ := 18) (b₂ := 0)
                      (fun hle0 s₆ hpc₆ hm₆ => by
                        have hle0' : target 0 ≤ v a 0 + v b 0 + v c 0 + v d 0 + v e 0 := by
                          rw [hR0', ht0] at hle0; linarith
                        have hif1 := embeds_ifRealLE_then hseq2
                        refine exec_mono (exec_ifRealLE hif1 hpc₆ (b₁ := 15) (b₂ := 0)
                          (fun hle1 s₇ hpc₇ hm₇ => by
                            have hle1' : target 1 ≤ v a 1 + v b 1 + v c 1 + v d 1 + v e 1 := by
                              rw [hm₆, hR1', ht1] at hle1; linarith
                            have hif2 := embeds_ifRealLE_then hif1
                            refine exec_mono (exec_ifRealLE hif2 hpc₇ (b₁ := 10) (b₂ := 0)
                              (fun hle2 s₈ hpc₈ hm₈ => by
                                have hle2' : target 2 ≤ v a 2 + v b 2 + v c 2 + v d 2 + v e 2 := by
                                  rw [hm₇, hm₆, hR2', ht2] at hle2; linarith
                                have hms8 : (memOf s₈).natReg = (memOf s).natReg := by
                                  rw [hm₈, hm₇, hm₆, hnat₅]
                                exact progAcceptFive_spec (embeds_ifRealLE_then hif2) hpc₈
                                  (by rw [hms8]; exact hA) (by rw [hms8]; exact hB)
                                  (by rw [hms8]; exact hC) (by rw [hms8]; exact hD)
                                  (by rw [hms8]; exact hE)
                                  hab hbc hcd hdk hek hea heb hec hed
                                  (fin3_forall hle0' hle1' hle2'))
                              (fun hlt2 s₈ hpc₈ hm₈ => exec_empty hpc₈ ⟨by rw [hm₈, hm₇, hm₆, hnat₅],
                                fun x hx => by rw [hm₈, hm₇, hm₆]; exact hreal₅ x hx,
                                Or.inr (Or.inr (Or.inr (Or.inr fun hall => by
                                  rw [hm₇, hm₆, hR2', ht2] at hlt2
                                  have := hall 2; linarith)))⟩))
                              (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h))
                          (fun hlt1 s₇ hpc₇ hm₇ => exec_empty hpc₇ ⟨by rw [hm₇, hm₆, hnat₅],
                            fun x hx => by rw [hm₇, hm₆]; exact hreal₅ x hx,
                            Or.inr (Or.inr (Or.inr (Or.inr fun hall => by
                              rw [hm₆, hR1', ht1] at hlt1
                              have := hall 1; linarith)))⟩))
                          (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h))
                      (fun hlt0 s₆ hpc₆ hm₆ => exec_empty hpc₆ ⟨by rw [hm₆, hnat₅],
                        fun x hx => by rw [hm₆]; exact hreal₅ x hx,
                        Or.inr (Or.inr (Or.inr (Or.inr fun hall => by
                          rw [hR0', ht0] at hlt0
                          have := hall 0; linarith)))⟩))
                      (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h)))
                (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h)))
            (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h)))
        (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h)))
    (by split_ifs <;> omega) (fun _ h => h) (fun _ h => h)

/-! ## Subprogram 3: Scan Index Range `[fScanI, fScanEnd)` (`≤ 40 * (R - L) + 1` steps) -/

def progScanRange : Prog :=
  .whileNatLT fScanI fScanEnd
    (.seq (Prog.block [
      .natAdd fAddr1 rBase fScanI,
      .natLoad fE fAddr1
    ])
    (.seq progCheckCand
      (Prog.block [.natAdd fScanI fScanI rOne])))

lemma progScanRange_spec {big : List Instruction} {off k L R a b c d : ℕ}
    {v : ℕ → Vector} {target : Vector} {s : State}
    (hemb : Embeds big off progScanRange) (hpc : s.pc = off)
    (hLR : L ≤ R) (hRk : R ≤ k)
    (hOne : (memOf s).natReg rOne = 1) (hBase : (memOf s).natReg rBase = 100)
    (hPerm : IsIdxPerm k (idxOf (memOf s)))
    (hSI : (memOf s).natReg fScanI = L) (hSE : (memOf s).natReg fScanEnd = R)
    (hA : (memOf s).natReg fA = a) (hB : (memOf s).natReg fB = b)
    (hC : (memOf s).natReg fC = c) (hD : (memOf s).natReg fD = d)
    (hR0 : (memOf s).realReg frR0 = target 0 - v a 0 - v b 0 - v c 0 - v d 0)
    (hR1 : (memOf s).realReg frR1 = target 1 - v a 1 - v b 1 - v c 1 - v d 1)
    (hR2 : (memOf s).realReg frR2 = target 2 - v a 2 - v b 2 - v c 2 - v d 2)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdk : d < k) :
    Exec big off progScanRange.len k v target s
      (fun mem =>
        (∀ x, x ≠ fAddr1 → x ≠ fScanI → x ≠ fE → mem.natReg x = (memOf s).natReg x) ∧
        (∀ x, x < 9 ∨ 12 ≤ x → mem.realReg x = (memOf s).realReg x) ∧
        (∀ i, L ≤ i → i < R → NoValidFifth v target a b c d (idxOf (memOf s) i)))
      (CorrectAnswer big k 5 v target) (40 * (R - L) + 1) := by
  let m0 := memOf s
  let ScanInv : Mem → Prop := fun mem =>
    (∀ x, x ≠ fAddr1 → x ≠ fScanI → x ≠ fE → mem.natReg x = m0.natReg x) ∧
    (∀ x, x < 9 ∨ 12 ≤ x → mem.realReg x = m0.realReg x) ∧
    L ≤ mem.natReg fScanI ∧ mem.natReg fScanI ≤ R ∧
    (∀ i, L ≤ i → i < mem.natReg fScanI → NoValidFifth v target a b c d (idxOf m0 i))
  have hwhile := exec_whileNatLT_const (k := k) (v := v) (target := target)
    (H := CorrectAnswer big k 5 v target) (Inv := ScanInv)
    (M := fun mem => mem.natReg fScanEnd - mem.natReg fScanI) (cost := 38) hemb
    (fun s₁ hpc₁ ⟨hnat₁, hreal₁, hgeL, hleR, hdone₁⟩ hlt₁ => by
      have hSE₁ : (memOf s₁).natReg fScanEnd = R := by
        rw [hnat₁ fScanEnd (by decide) (by decide) (by decide)]; exact hSE
      set cur := (memOf s₁).natReg fScanI
      have hcur_lt : cur < R := by rw [hSE₁] at hlt₁; exact hlt₁
      refine ⟨by omega, ?_⟩
      have hbody := embeds_whileNatLT_body hemb
      have hb1 := embeds_seq_left hbody
      have hb23 := embeds_seq_right hbody
      have hb2 := embeds_seq_left hb23
      have hb3 := embeds_seq_right hb23
      have hBase₁ : (memOf s₁).natReg rBase = 100 := by
        rw [hnat₁ rBase (by decide) (by decide) (by decide)]; exact hBase
      have hidx_cur : (memOf s₁).natReg (100 + cur) = idxOf m0 cur := by
        rw [hnat₁ (100 + cur) (by dsimp [fAddr1]; omega) (by dsimp [fScanI]; omega)
          (by dsimp [fE]; omega)]
        rfl
      refine exec_mono (exec_seq (b₂ := 36) (exec_block (by rfl) hb1 hpc₁
        (Q := fun mem =>
          (∀ x, x ≠ fAddr1 → x ≠ fScanI → x ≠ fE → mem.natReg x = m0.natReg x) ∧
          (∀ x, x < 9 ∨ 12 ≤ x → mem.realReg x = m0.realReg x) ∧
          mem.natReg fScanI = cur ∧ mem.natReg fE = idxOf m0 cur) ?_) ?_)
        (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
      · set m1 := (memOf s₁).putNat fAddr1 (100 + cur)
        set m2 := m1.putNat fE (idxOf m0 cur)
        have hs1 : instrMem k v target (.natAdd fAddr1 rBase fScanI) (memOf s₁) = m1 := by
          simp only [instrMem, hBase₁, m1]; rfl
        have hs2 : instrMem k v target (.natLoad fE fAddr1) m1 = m2 := by
          simp only [instrMem, m1, Mem.putNat, Function.update_self,
            Function.update_of_ne (show 100 + cur ≠ fAddr1 by dsimp [fAddr1]; omega),
            hidx_cur, m2]
        have hblk : execBlock k v target [.natAdd fAddr1 rBase fScanI, .natLoad fE fAddr1] (memOf s₁) = m2 := by
          simp only [execBlock, hs1, hs2]
        rw [hblk]
        refine ⟨fun x hx1 hx2 hx3 => ?_, fun x hx => ?_, ?_, ?_⟩
        · simp only [m2, m1, Mem.putNat, Function.update_of_ne hx3, Function.update_of_ne hx1]
          exact hnat₁ x hx1 hx2 hx3
        · simp only [m2, m1, Mem.putNat]; exact hreal₁ x hx
        · simp only [m2, m1, Mem.putNat, Function.update_of_ne (by decide : fScanI ≠ fE),
            Function.update_of_ne (by decide : fScanI ≠ fAddr1)]; rfl
        · simp only [m2, Mem.putNat, Function.update_self]
      · intro s₂ hpc₂ ⟨hnat₂, hreal₂, hSI₂, hE₂⟩
        have hcand := progCheckCand_spec hb2 hpc₂
          (by rw [hnat₂ fA (by decide) (by decide) (by decide)]; exact hA)
          (by rw [hnat₂ fB (by decide) (by decide) (by decide)]; exact hB)
          (by rw [hnat₂ fC (by decide) (by decide) (by decide)]; exact hC)
          (by rw [hnat₂ fD (by decide) (by decide) (by decide)]; exact hD)
          hE₂
          (by rw [hreal₂ frR0 (Or.inl (by decide))]; exact hR0)
          (by rw [hreal₂ frR1 (Or.inl (by decide))]; exact hR1)
          (by rw [hreal₂ frR2 (Or.inl (by decide))]; exact hR2)
          hab hbc hcd hdk (hPerm.1 cur (by omega))
        refine exec_mono (exec_seq (b₂ := 1) hcand ?_) (by omega) (fun _ h => h) (fun _ h => h)
        intro s₃ hpc₃ ⟨hnat₃, hreal₃, hnv₃⟩
        have hOne₃ : (memOf s₃).natReg rOne = 1 := by
          rw [hnat₃, hnat₂ rOne (by decide) (by decide) (by decide)]; exact hOne
        have hSI₃ : (memOf s₃).natReg fScanI = cur := by rw [hnat₃]; exact hSI₂
        refine exec_block (by rfl) hb3 hpc₃ ?_
        have hs1 : instrMem k v target (.natAdd fScanI fScanI rOne) (memOf s₃) =
            (memOf s₃).putNat fScanI (cur + 1) := by
          simp only [instrMem, hSI₃, hOne₃]
        have hblk : execBlock k v target [.natAdd fScanI fScanI rOne] (memOf s₃) =
            (memOf s₃).putNat fScanI (cur + 1) := by
          simp only [execBlock, hs1]
        rw [hblk]
        refine ⟨⟨fun x hx1 hx2 hx3 => ?_, fun x hx => ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [Mem.putNat, Function.update_of_ne hx2, hnat₃]
          exact hnat₂ x hx1 hx2 hx3
        · simp only [Mem.putNat]; rw [hreal₃ x hx]; exact hreal₂ x hx
        · simp only [Mem.putNat, Function.update_self]; omega
        · simp only [Mem.putNat, Function.update_self]; omega
        · intro i hi1 hi2
          simp only [Mem.putNat, Function.update_self] at hi2
          by_cases hieq : i = cur
          · subst hieq; exact hnv₃
          · exact hdone₁ i hi1 (by omega)
        · simp only [Mem.putNat, Function.update_self,
            Function.update_of_ne (by decide : fScanEnd ≠ fScanI), hnat₃]
          rw [hnat₂ fScanEnd (by decide) (by decide) (by decide), hSE, hSE₁]
          omega)
    hpc ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, by rw [hSI], by rw [hSI]; exact hLR,
      fun i hi1 hi2 => by rw [hSI] at hi2; omega⟩
  refine exec_mono hwhile (by rw [hSI, hSE]; omega) ?_ (fun _ h => h)
  intro mem ⟨⟨hnat, hreal, _, hleR, hdone⟩, hgeR⟩
  have hSE' : mem.natReg fScanEnd = R := by
    rw [hnat fScanEnd (by decide) (by decide) (by decide)]; exact hSE
  have hSI' : mem.natReg fScanI = R := by omega
  exact ⟨hnat, hreal, fun i hi1 hi2 => hdone i hi1 (by omega)⟩

/-! ## Subprogram 4: Compute Remaining Target `frR c := target c - v a c - v b c - v c c - v d c` -/

def progLoadRemAxis (ax : Fin 3) (dst frT : ℕ) : Prog :=
  Prog.block [
    .readPoint frTmp0 fA ax, .realSub dst frT frTmp0,
    .readPoint frTmp0 fB ax, .realSub dst dst frTmp0,
    .readPoint frTmp0 fC ax, .realSub dst dst frTmp0,
    .readPoint frTmp0 fD ax, .realSub dst dst frTmp0
  ]

lemma progLoadRemAxis_spec {big : List Instruction} {off k a b c d dst frT : ℕ}
    {ax : Fin 3} {v : ℕ → Vector} {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off (progLoadRemAxis ax dst frT)) (hpc : s.pc = off)
    (hne_dst_tmp : dst ≠ frTmp0) (hne_T_tmp : frT ≠ frTmp0)
    (hA : (memOf s).natReg fA = a) (hB : (memOf s).natReg fB = b)
    (hC : (memOf s).natReg fC = c) (hD : (memOf s).natReg fD = d)
    (ha : a < k) (hb : b < k) (hc : c < k) (hd : d < k)
    (hT : (memOf s).realReg frT = target ax) :
    Exec big off (progLoadRemAxis ax dst frT).len k v target s
      (fun mem =>
        mem.natReg = (memOf s).natReg ∧
        (∀ x, x ≠ dst → x ≠ frTmp0 → mem.realReg x = (memOf s).realReg x) ∧
        mem.realReg dst = target ax - v a ax - v b ax - v c ax - v d ax) H 8 := by
  refine exec_mono (exec_block (by rfl) hemb hpc ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  set m0 := memOf s
  set r1 := target ax - v a ax
  set r2 := r1 - v b ax
  set r3 := r2 - v c ax
  set r4 := r3 - v d ax
  set m1 := m0.putReal frTmp0 (v a ax)
  set m2 := m1.putReal dst r1
  set m3 := m2.putReal frTmp0 (v b ax)
  set m4 := m3.putReal dst r2
  set m5 := m4.putReal frTmp0 (v c ax)
  set m6 := m5.putReal dst r3
  set m7 := m6.putReal frTmp0 (v d ax)
  set m8 := m7.putReal dst r4
  have hs1 : instrMem k v target (.readPoint frTmp0 fA ax) m0 = m1 := by
    simp only [instrMem, m0, hA, if_pos ha, m1]
  have hs2 : instrMem k v target (.realSub dst frT frTmp0) m1 = m2 := by
    simp only [instrMem, m1, Mem.putReal, Function.update_of_ne hne_T_tmp,
      Function.update_self, m0, hT, m2, r1]
  have hs3 : instrMem k v target (.readPoint frTmp0 fB ax) m2 = m3 := by
    simp only [instrMem, m2, m1, Mem.putReal, m0, hB, if_pos hb, m3]
  have hs4 : instrMem k v target (.realSub dst dst frTmp0) m3 = m4 := by
    simp only [instrMem, m3, m2, Mem.putReal, Function.update_of_ne hne_dst_tmp,
      Function.update_self, m4, r2]
  have hs5 : instrMem k v target (.readPoint frTmp0 fC ax) m4 = m5 := by
    simp only [instrMem, m4, m3, m2, m1, Mem.putReal, m0, hC, if_pos hc, m5]
  have hs6 : instrMem k v target (.realSub dst dst frTmp0) m5 = m6 := by
    simp only [instrMem, m5, m4, Mem.putReal, Function.update_of_ne hne_dst_tmp,
      Function.update_self, m6, r3]
  have hs7 : instrMem k v target (.readPoint frTmp0 fD ax) m6 = m7 := by
    simp only [instrMem, m6, m5, m4, m3, m2, m1, Mem.putReal, m0, hD, if_pos hd, m7]
  have hs8 : instrMem k v target (.realSub dst dst frTmp0) m7 = m8 := by
    simp only [instrMem, m7, m6, Mem.putReal, Function.update_of_ne hne_dst_tmp,
      Function.update_self, m8, r4]
  have hblk : execBlock k v target [
    .readPoint frTmp0 fA ax, .realSub dst frT frTmp0,
    .readPoint frTmp0 fB ax, .realSub dst dst frTmp0,
    .readPoint frTmp0 fC ax, .realSub dst dst frTmp0,
    .readPoint frTmp0 fD ax, .realSub dst dst frTmp0] m0 = m8 := by
    simp only [execBlock, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  rw [hblk]
  refine ⟨by simp only [m8, m7, m6, m5, m4, m3, m2, m1, Mem.putReal, m0], ?_, ?_⟩
  · intro x hx1 hx2
    simp only [m8, m7, m6, m5, m4, m3, m2, m1, Mem.putReal,
      Function.update_of_ne hx1, Function.update_of_ne hx2, m0]
  · simp only [m8, Mem.putReal, Function.update_self, r4, r3, r2, r1]

def progLoadRem : Prog :=
  .seq (progLoadRemAxis 0 frR0 frT0)
    (.seq (progLoadRemAxis 1 frR1 frT1) (progLoadRemAxis 2 frR2 frT2))

lemma progLoadRem_spec {big : List Instruction} {off k a b c d : ℕ}
    {v : ℕ → Vector} {target : Vector} {s : State} {H : State → Prop}
    (hemb : Embeds big off progLoadRem) (hpc : s.pc = off)
    (hA : (memOf s).natReg fA = a) (hB : (memOf s).natReg fB = b)
    (hC : (memOf s).natReg fC = c) (hD : (memOf s).natReg fD = d)
    (ha : a < k) (hb : b < k) (hc : c < k) (hd : d < k)
    (hT0 : (memOf s).realReg frT0 = target 0)
    (hT1 : (memOf s).realReg frT1 = target 1)
    (hT2 : (memOf s).realReg frT2 = target 2) :
    Exec big off progLoadRem.len k v target s
      (fun mem =>
        mem.natReg = (memOf s).natReg ∧
        (∀ x, x < 6 ∨ 10 ≤ x → mem.realReg x = (memOf s).realReg x) ∧
        mem.realReg frR0 = target 0 - v a 0 - v b 0 - v c 0 - v d 0 ∧
        mem.realReg frR1 = target 1 - v a 1 - v b 1 - v c 1 - v d 1 ∧
        mem.realReg frR2 = target 2 - v a 2 - v b 2 - v c 2 - v d 2) H 24 := by
  have h1 := embeds_seq_left hemb
  have h23 := embeds_seq_right hemb
  have h2 := embeds_seq_left h23
  have h3 := embeds_seq_right h23
  refine exec_mono (exec_seq (b₂ := 16)
    (progLoadRemAxis_spec h1 hpc (by decide) (by decide) hA hB hC hD ha hb hc hd hT0) ?_)
    (by omega) (fun _ h => h) (fun _ h => h)
  intro s₁ hpc₁ ⟨hnat₁, hreal₁, hr0₁⟩
  refine exec_mono (exec_seq (b₂ := 8)
    (progLoadRemAxis_spec h2 hpc₁ (by decide) (by decide)
      (by rw [hnat₁]; exact hA) (by rw [hnat₁]; exact hB)
      (by rw [hnat₁]; exact hC) (by rw [hnat₁]; exact hD) ha hb hc hd
      (by rw [hreal₁ frT1 (by decide) (by decide)]; exact hT1)) ?_)
    (by omega) (fun _ h => h) (fun _ h => h)
  intro s₂ hpc₂ ⟨hnat₂, hreal₂, hr1₂⟩
  refine exec_mono
    (progLoadRemAxis_spec h3 hpc₂ (by decide) (by decide)
      (by rw [hnat₂, hnat₁]; exact hA) (by rw [hnat₂, hnat₁]; exact hB)
      (by rw [hnat₂, hnat₁]; exact hC) (by rw [hnat₂, hnat₁]; exact hD) ha hb hc hd
      (by rw [hreal₂ frT2 (by decide) (by decide), hreal₁ frT2 (by decide) (by decide)]; exact hT2))
    le_rfl ?_ (fun _ h => h)
  intro mem ⟨hnat₃, hreal₃, hr2₃⟩
  refine ⟨by rw [hnat₃, hnat₂, hnat₁], fun x hx => ?_, ?_, ?_, hr2₃⟩
  · rw [hreal₃ x (by dsimp [frR2]; omega) (by dsimp [frTmp0]; omega),
        hreal₂ x (by dsimp [frR1]; omega) (by dsimp [frTmp0]; omega),
        hreal₁ x (by dsimp [frR0]; omega) (by dsimp [frTmp0]; omega)]
  · rw [hreal₃ frR0 (by decide) (by decide), hreal₂ frR0 (by decide) (by decide)]; exact hr0₁
  · rw [hreal₃ frR1 (by decide) (by decide)]; exact hr1₂

/-! ## Subprogram 5: Query One Full `x`-Block (`≤ 270 * m + 3` steps) -/

def progQueryBlock : Prog :=
  .seq (Prog.block [
    .natAdd fBaseQ fBaseP rZero,
    .natAdd fPtrY fRowPtrY rZero
  ])
  (.whileNatLT fBaseQ fBlockEnd (
    .seq (progAddMin fCellEnd fBaseQ fM fBlockEnd)
    (.seq (Prog.block [
      .natAdd fAddr1 fPtrY rOne,
      .natAdd fAddr1 fAddr1 rOne,
      .realLoad frMin fAddr1,
      .natAdd fAddr1 fAddr1 rOne,
      .realLoad frMax fAddr1
    ])
    (.seq (.ifRealLE frR1 frMax
      (.ifRealLE frR1 frMin
        (.seq (Prog.block [.natAdd fScanI fBaseQ rZero])
          (.seq (progAddMin fScanEnd fBaseQ fFive fCellEnd) progScanRange))
        (.seq (Prog.block [
          .natAdd fScanI fBaseQ rZero,
          .natAdd fScanEnd fCellEnd rZero
        ]) progScanRange))
      .empty)
    (Prog.block [
      .natAdd fBaseQ fBaseQ fM,
      .natAdd fPtrY fPtrY fFour
    ])))))

lemma progQueryBlock_spec {big : List Instruction} {off k p a b c d : ℕ}
    {v : ℕ → Vector} {target : Vector} {s : State}
    (hemb : Embeds big off progQueryBlock) (hpc : s.pc = off)
    (hG : GridBuilt k v target (memOf s))
    (hp_lt : p * (cubeCeil k) ^ 2 < k)
    (hBP : (memOf s).natReg fBaseP = p * (cubeCeil k) ^ 2)
    (hBE : (memOf s).natReg fBlockEnd = min ((p + 1) * (cubeCeil k) ^ 2) k)
    (_hPX : (memOf s).natReg fPtrX = 100 + 4 * p)
    (hRY : (memOf s).natReg fRowPtrY = 100 + 4 * (p * cubeCeil k))
    (hA : (memOf s).natReg fA = a) (hB : (memOf s).natReg fB = b)
    (hC : (memOf s).natReg fC = c) (hD : (memOf s).natReg fD = d)
    (hR0 : (memOf s).realReg frR0 = target 0 - v a 0 - v b 0 - v c 0 - v d 0)
    (hR1 : (memOf s).realReg frR1 = target 1 - v a 1 - v b 1 - v c 1 - v d 1)
    (hR2 : (memOf s).realReg frR2 = target 2 - v a 2 - v b 2 - v c 2 - v d 2)
    (hFullX : target 0 - v a 0 - v b 0 - v c 0 - v d 0 ≤ (memOf s).realReg (100 + 4 * p))
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdk : d < k) :
    let m := cubeCeil k
    let Lp := p * m ^ 2
    let Rp := min ((p + 1) * m ^ 2) k
    Exec big off progQueryBlock.len k v target s
      (fun mem =>
        (∀ x, x ≠ fAddr1 → x ≠ fBaseQ → x ≠ fCellEnd → x ≠ fPtrY →
          x ≠ fScanI → x ≠ fScanEnd → x ≠ fE → mem.natReg x = (memOf s).natReg x) ∧
        (∀ x, x < 9 ∨ 100 ≤ x → mem.realReg x = (memOf s).realReg x) ∧
        (∀ i, Lp ≤ i → i < Rp → NoValidFifth v target a b c d (idxOf (memOf s) i)))
      (CorrectAnswer big k 5 v target) (270 * m + 3) := by
  intro m Lp Rp
  classical
  have hm_pos : 1 ≤ m := cubeCeil_pos k
  have hRp_le_k : Rp ≤ k := Nat.min_le_right _ _
  have hRp_le_blk : Rp ≤ (p + 1) * m ^ 2 := Nat.min_le_left _ _
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  let m0 := memOf s
  let R0val := target 0 - v a 0 - v b 0 - v c 0 - v d 0
  let R1val := target 1 - v a 1 - v b 1 - v c 1 - v d 1
  let hasBndY : ℕ → Prop := fun q0 =>
    ∃ q' < m, q0 ≤ q' ∧ Lp + q' * m < Rp ∧
      m0.realReg (100 + 4 * (p * m + q') + 2) < R1val ∧
      R1val ≤ m0.realReg (100 + 4 * (p * m + q') + 3)
  let QInv : Mem → Prop := fun mem =>
    (∀ x, x ≠ fAddr1 → x ≠ fBaseQ → x ≠ fCellEnd → x ≠ fPtrY →
      x ≠ fScanI → x ≠ fScanEnd → x ≠ fE → mem.natReg x = m0.natReg x) ∧
    (∀ x, x < 9 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
    (∃ q ≤ m, mem.natReg fBaseQ = Lp + q * m ∧ mem.natReg fPtrY = 100 + 4 * (p * m + q) ∧
      (∀ i, Lp ≤ i → i < min (Lp + q * m) Rp → NoValidFifth v target a b c d (idxOf m0 i)))
  let Φq : Mem → ℕ := fun mem =>
    let q := (mem.natReg fBaseQ - Lp) / m
    (m - q) * 230 + if hasBndY q then 40 * m else 0
  have hq_div : ∀ q, (Lp + q * m - Lp) / m = q := by
    intro q
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel q (by omega)
  refine exec_mono (exec_seq (b₂ := 270 * m + 1)
    (exec_block (by rfl) hemb1 hpc (Q := fun mem => QInv mem ∧ Φq mem ≤ 270 * m) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · have hz' : m0.natReg rZero = 0 := hG.1.2.2.1
    have hBP' : m0.natReg fBaseP = Lp := hBP
    have hRY' : m0.natReg fRowPtrY = 100 + 4 * (p * m) := hRY
    have h1 : instrMem k v target (.natAdd fBaseQ fBaseP rZero) m0 = m0.putNat fBaseQ Lp := by
      simp only [instrMem, hBP', hz', Nat.add_zero]
    have h2 : instrMem k v target (.natAdd fPtrY fRowPtrY rZero) (m0.putNat fBaseQ Lp) =
        (m0.putNat fBaseQ Lp).putNat fPtrY (100 + 4 * (p * m)) := by
      simp only [instrMem, Mem.putNat, Function.update_of_ne (by decide : fRowPtrY ≠ fBaseQ),
        Function.update_of_ne (by decide : rZero ≠ fBaseQ), hRY', hz', Nat.add_zero]
    have hnat : ∀ x, (execBlock k v target
        [.natAdd fBaseQ fBaseP rZero, .natAdd fPtrY fRowPtrY rZero] m0).natReg x =
        if x = fPtrY then 100 + 4 * (p * m)
        else if x = fBaseQ then Lp else m0.natReg x := by
      intro x; simp only [execBlock, h1, h2]; simp only [Mem.putNat, Function.update_apply]
    have hreal : (execBlock k v target
        [.natAdd fBaseQ fBaseP rZero, .natAdd fPtrY fRowPtrY rZero] m0).realReg = m0.realReg := by
      simp only [execBlock, h1, h2]; rfl
    refine ⟨⟨fun x _ hx2 _ hx4 _ _ _ => by rw [hnat, if_neg hx4, if_neg hx2],
      fun _ _ => by rw [hreal],
      ⟨0, Nat.zero_le m, by rw [hnat]; simp, by rw [hnat]; simp, fun i hi1 hi2 => by omega⟩⟩, ?_⟩
    dsimp only [Φq]
    rw [hnat, if_neg (by decide), if_pos rfl, Nat.sub_self, Nat.zero_div, Nat.sub_zero]
    split_ifs <;> omega
  · intro s₁ hpc₁ ⟨hQ₁, hΦ₁⟩
    have hwhile := exec_whileNatLT_potential (k := k) (v := v) (target := target)
      (H := CorrectAnswer big k 5 v target) (Inv := QInv) (Φ := Φq) hemb2
      (fun s₂ hpc₂ ⟨hnat₂, hreal₂, q, hqle, hBQ₂, hPY₂, hdone₂⟩ hlt₂ => by
        have hBE₂ : (memOf s₂).natReg fBlockEnd = Rp := by
          rw [hnat₂ fBlockEnd (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]
          exact hBE
        have hLq_lt_Rp : Lp + q * m < Rp := by rw [hBQ₂, hBE₂] at hlt₂; exact hlt₂
        have hq_lt_m : q < m := by
          have hmul : (p + 1) * m ^ 2 = Lp + m * m := by dsimp only [Lp]; ring
          have : q * m < m * m := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        let Lq := Lp + q * m
        let Rq := min (Lp + (q + 1) * m) Rp
        have hLq_add_m : Lq + m = Lp + (q + 1) * m := by dsimp only [Lq]; ring
        have hLq_lt_Rq : Lq < Rq := by dsimp only [Rq, Lq]; omega
        have hRq_le_Rp : Rq ≤ Rp := Nat.min_le_right _ _
        have hlen_le_m : Rq - Lq ≤ m := by dsimp only [Rq, Lq]; omega
        have hΦ₂ : Φq (memOf s₂) = (m - q) * 230 + if hasBndY q then 40 * m else 0 := by
          dsimp only [Φq]; rw [hBQ₂, hq_div q]
        have hbody := embeds_whileNatLT_body hemb2
        have hb1 := embeds_seq_left hbody
        have hb234 := embeds_seq_right hbody
        have hb2 := embeds_seq_left hb234
        have hb34 := embeds_seq_right hb234
        have hb3 := embeds_seq_left hb34
        have hb4 := embeds_seq_right hb34
        let minYv := m0.realReg (100 + 4 * (p * m + q) + 2)
        let maxYv := m0.realReg (100 + 4 * (p * m + q) + 3)
        let isBnd : Prop := minYv < R1val ∧ R1val ≤ maxYv
        let stepCost : ℕ := if isBnd then 40 * m + 20 else 225
        have hdrop_ineq :
            ((m - (q + 1)) * 230 + if hasBndY (q + 1) then 40 * m else 0) + stepCost + 2 ≤
            Φq (memOf s₂) := by
          rw [hΦ₂]
          have hmul_sub : (m - q) * 230 = (m - (q + 1)) * 230 + 230 := by
            have : m - q = (m - (q + 1)) + 1 := by omega
            rw [this]; ring
          by_cases hB : isBnd
          · have hhas_q : hasBndY q := ⟨q, hq_lt_m, le_rfl, hLq_lt_Rp, hB.1, hB.2⟩
            have hnot_q1 : ¬ hasBndY (q + 1) := by
              rintro ⟨q', hq'm, hq'ge, hq'lt, hmin', _⟩
              have hmono := hG.2.2.2.2.2.1 p hp_lt q q' (by omega) hq'm hq'lt
              linarith [hB.2]
            dsimp only [stepCost]
            rw [if_pos hB, if_pos hhas_q, if_neg hnot_q1, hmul_sub]
            linarith only [hm_pos]
          · have himp : hasBndY (q + 1) → hasBndY q := by
              rintro ⟨q', h1, h2, h3, h4, h5⟩
              exact ⟨q', h1, by omega, h3, h4, h5⟩
            dsimp only [stepCost]
            rw [if_neg hB, hmul_sub]
            by_cases h1 : hasBndY (q + 1)
            · rw [if_pos h1, if_pos (himp h1)]; linarith only [hm_pos]
            · rw [if_neg h1]
              by_cases h0 : hasBndY q
              · rw [if_pos h0]; linarith only [hm_pos]
              · rw [if_neg h0]; linarith only [hm_pos]
        refine ⟨stepCost, by omega, ?_⟩
        have hZero₂ : (memOf s₂).natReg rZero = 0 := by
          rw [hnat₂ rZero (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]
          exact hG.1.2.2.1
        have hM₂ : (memOf s₂).natReg fM = m := by
          rw [hnat₂ fM (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]
          exact hG.1.2.2.2.2.2.1
        refine exec_mono (exec_seq (b₂ := stepCost - 3)
          (progAddMin_spec hb1 hpc₂ (by decide) (by decide) hZero₂) ?_)
          (by dsimp only [stepCost]; split_ifs <;> omega) (fun _ h => h) (fun _ h => h)
        intro s₃ hpc₃ hm₃
        have hCE_val : min ((memOf s₂).natReg fBaseQ + (memOf s₂).natReg fM) ((memOf s₂).natReg fBlockEnd) = Rq := by
          rw [hBQ₂, hM₂, hBE₂]; dsimp only [Rq]; rw [hLq_add_m]
        rw [hCE_val] at hm₃
        have hnat₃ : ∀ x, x ≠ fAddr1 → x ≠ fBaseQ → x ≠ fCellEnd → x ≠ fPtrY →
            x ≠ fScanI → x ≠ fScanEnd → x ≠ fE → (memOf s₃).natReg x = m0.natReg x := by
          intro x hx1 hx2 hx3 hx4 hx5 hx6 hx7
          simp only [hm₃, Mem.putNat, Function.update_of_ne hx3]
          exact hnat₂ x hx1 hx2 hx3 hx4 hx5 hx6 hx7
        have hreal₃ : ∀ x, x < 9 ∨ 100 ≤ x → (memOf s₃).realReg x = m0.realReg x := by
          intro x hx; rw [hm₃]; exact hreal₂ x hx
        have hBQ₃ : (memOf s₃).natReg fBaseQ = Lq := by
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fBaseQ ≠ fCellEnd)]; exact hBQ₂
        have hCE₃ : (memOf s₃).natReg fCellEnd = Rq := by
          simp only [hm₃, Mem.putNat, Function.update_self]
        have hPY₃ : (memOf s₃).natReg fPtrY = 100 + 4 * (p * m + q) := by
          simp only [hm₃, Mem.putNat, Function.update_of_ne (by decide : fPtrY ≠ fCellEnd)]; exact hPY₂
        have hOne₃ : (memOf s₃).natReg rOne = 1 := by
          rw [hnat₃ rOne (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]
          exact hG.1.2.2.2.1
        refine exec_mono (exec_seq (b₂ := stepCost - 8)
          (exec_block (by rfl) hb2 hpc₃
            (Q := fun mem =>
              (∀ x, x ≠ fAddr1 → x ≠ fBaseQ → x ≠ fCellEnd → x ≠ fPtrY →
                x ≠ fScanI → x ≠ fScanEnd → x ≠ fE → mem.natReg x = m0.natReg x) ∧
              (∀ x, x < 9 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
              mem.natReg fBaseQ = Lq ∧ mem.natReg fCellEnd = Rq ∧
              mem.natReg fPtrY = 100 + 4 * (p * m + q) ∧
              mem.realReg frMin = minYv ∧ mem.realReg frMax = maxYv) ?_) ?_)
          (by simp only [List.length_cons, List.length_nil]; dsimp only [stepCost]; split_ifs <;> omega)
          (fun _ h => h) (fun _ h => h)
        · set a1 := 100 + 4 * (p * m + q) + 1
          set a2 := 100 + 4 * (p * m + q) + 2
          set a3 := 100 + 4 * (p * m + q) + 3
          set ma1 := (memOf s₃).putNat fAddr1 a1
          set ma2 := ma1.putNat fAddr1 a2
          set ma3 := ma2.putReal frMin minYv
          set ma4 := ma3.putNat fAddr1 a3
          set ma5 := ma4.putReal frMax maxYv
          have hs1 : instrMem k v target (.natAdd fAddr1 fPtrY rOne) (memOf s₃) = ma1 := by
            simp only [instrMem, hPY₃, hOne₃, ma1, a1]
          have hs2 : instrMem k v target (.natAdd fAddr1 fAddr1 rOne) ma1 = ma2 := by
            simp only [instrMem, ma1, Mem.putNat, Function.update_self,
              Function.update_of_ne (by decide : rOne ≠ fAddr1), hOne₃, ma2, a2, a1]
          have hs3 : instrMem k v target (.realLoad frMin fAddr1) ma2 = ma3 := by
            simp only [instrMem, ma2, ma1, Mem.putNat, Function.update_self,
              hreal₃ a2 (Or.inr (by dsimp only [a2]; omega)), ma3, minYv, a2]
          have hs4 : instrMem k v target (.natAdd fAddr1 fAddr1 rOne) ma3 = ma4 := by
            simp only [instrMem, ma3, ma2, ma1, Mem.putNat, Mem.putReal, Function.update_self,
              Function.update_of_ne (by decide : rOne ≠ fAddr1), hOne₃, ma4, a3, a2]
          have hs5 : instrMem k v target (.realLoad frMax fAddr1) ma4 = ma5 := by
            simp only [instrMem, ma4, ma3, ma2, ma1, Mem.putNat, Mem.putReal, Function.update_self,
              Function.update_of_ne (show a3 ≠ frMin by dsimp [frMin, a3]; omega),
              hreal₃ a3 (Or.inr (by dsimp only [a3]; omega)), ma5, maxYv, a3]
          have hblk : execBlock k v target [
            .natAdd fAddr1 fPtrY rOne, .natAdd fAddr1 fAddr1 rOne,
            .realLoad frMin fAddr1, .natAdd fAddr1 fAddr1 rOne, .realLoad frMax fAddr1] (memOf s₃) = ma5 := by
            simp only [execBlock, hs1, hs2, hs3, hs4, hs5]
          rw [hblk]
          refine ⟨fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [ma5, ma4, ma3, ma2, ma1, Mem.putNat, Mem.putReal, Function.update_of_ne hx1]
            exact hnat₃ x hx1 hx2 hx3 hx4 hx5 hx6 hx7
          · simp only [ma5, ma4, ma3, ma2, ma1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (show x ≠ frMax by dsimp [frMax]; omega),
              Function.update_of_ne (show x ≠ frMin by dsimp [frMin]; omega)]
            exact hreal₃ x hx
          · simp only [ma5, ma4, ma3, ma2, ma1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : fBaseQ ≠ fAddr1)]; exact hBQ₃
          · simp only [ma5, ma4, ma3, ma2, ma1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : fCellEnd ≠ fAddr1)]; exact hCE₃
          · simp only [ma5, ma4, ma3, ma2, ma1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : fPtrY ≠ fAddr1)]; exact hPY₃
          · simp only [ma5, ma4, ma3, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : frMin ≠ frMax), Function.update_self]
          · simp only [ma5, Mem.putReal, Function.update_self]
        · intro s₄ hpc₄ ⟨hnat₄, hreal₄, hBQ₄, hCE₄, hPY₄, hMin₄, hMax₄⟩
          have hR1₄ : (memOf s₄).realReg frR1 = R1val := by
            rw [hreal₄ frR1 (Or.inl (by decide))]; exact hR1
          have hidx₄ : idxOf (memOf s₄) = idxOf m0 := by
            funext t; dsimp only [idxOf]
            exact hnat₄ (100 + t) (by dsimp [fAddr1]; omega) (by dsimp [fBaseQ]; omega)
              (by dsimp [fCellEnd]; omega) (by dsimp [fPtrY]; omega)
              (by dsimp [fScanI]; omega) (by dsimp [fScanEnd]; omega) (by dsimp [fE]; omega)
          let Qcell : Mem → Prop := fun mem =>
            (∀ x, x ≠ fAddr1 → x ≠ fBaseQ → x ≠ fCellEnd → x ≠ fPtrY →
              x ≠ fScanI → x ≠ fScanEnd → x ≠ fE → mem.natReg x = m0.natReg x) ∧
            (∀ x, x < 9 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
            mem.natReg fBaseQ = Lq ∧ mem.natReg fPtrY = 100 + 4 * (p * m + q) ∧
            (∀ i, Lq ≤ i → i < Rq → NoValidFifth v target a b c d (idxOf m0 i))
          have hbranch := exec_mono (b₂ := stepCost - 10)
            (exec_ifRealLE (k := k) (v := v) (target := target) (Q := Qcell)
              (H := CorrectAnswer big k 5 v target) hb3 hpc₄
              (b₁ := if R1val ≤ minYv then 210 else 40 * m + 5) (b₂ := 0)
              (fun hleMax s₅ hpc₅ hm₅ => by
                have hleMax' : R1val ≤ maxYv := by rw [hR1₄, hMax₄] at hleMax; exact hleMax
                have hifMin := embeds_ifRealLE_then hb3
                refine exec_mono (exec_ifRealLE hifMin hpc₅ (b₁ := 208) (b₂ := 40 * m + 4)
                  (fun hleMin s₆ hpc₆ hm₆ => by
                    have hleMin' : R1val ≤ minYv := by rw [hm₅, hR1₄, hMin₄] at hleMin; exact hleMin
                    have hfull := embeds_ifRealLE_then hifMin
                    have hf1 := embeds_seq_left hfull
                    have hf23 := embeds_seq_right hfull
                    have hf2 := embeds_seq_left hf23
                    have hf3 := embeds_seq_right hf23
                    have hms6 : memOf s₆ = memOf s₄ := hm₆.trans hm₅
                    have hZ₄ : (memOf s₄).natReg rZero = 0 := by
                      rw [hnat₄ rZero (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide)]
                      exact hG.1.2.2.1
                    have hFive₄ : (memOf s₄).natReg fFive = 5 := by
                      rw [hnat₄ fFive (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide)]
                      exact hG.1.2.2.2.2.2.2.2.2.2.1
                    refine exec_mono (exec_seq (b₂ := 207) (exec_block (by rfl) hf1 hpc₆
                      (Q := fun mem => mem = (memOf s₄).putNat fScanI Lq)
                      (by rw [hms6]; simp only [execBlock, instrMem, hBQ₄, hZ₄, Nat.add_zero])) ?_)
                      (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
                    intro s₇ hpc₇ hm₇
                    have hZero₇ : (memOf s₇).natReg rZero = 0 := by
                      simp only [hm₇, Mem.putNat, Function.update_of_ne (by decide : rZero ≠ fScanI), hZ₄]
                    refine exec_mono (exec_seq (b₂ := 201)
                      (progAddMin_spec hf2 hpc₇ (by decide) (by decide) hZero₇) ?_)
                      (by omega) (fun _ h => h) (fun _ h => h)
                    intro s₈ hpc₈ hm₈
                    have hSE_val : min ((memOf s₇).natReg fBaseQ + (memOf s₇).natReg fFive)
                        ((memOf s₇).natReg fCellEnd) = min (Lq + 5) Rq := by
                      simp only [hm₇, Mem.putNat,
                        Function.update_of_ne (by decide : fBaseQ ≠ fScanI),
                        Function.update_of_ne (by decide : fFive ≠ fScanI),
                        Function.update_of_ne (by decide : fCellEnd ≠ fScanI),
                        hBQ₄, hCE₄, hFive₄]
                    rw [hSE_val] at hm₈
                    have hnat₈ : ∀ x, x ≠ fScanI → x ≠ fScanEnd → (memOf s₈).natReg x = (memOf s₄).natReg x := by
                      intro x hx1 hx2
                      simp only [hm₈, hm₇, Mem.putNat, Function.update_of_ne hx2, Function.update_of_ne hx1]
                    have hreal₈ : (memOf s₈).realReg = (memOf s₄).realReg := by rw [hm₈, hm₇]; rfl
                    have hidx₈ : idxOf (memOf s₈) = idxOf m0 := by
                      funext t; dsimp only [idxOf]
                      rw [hnat₈ (100 + t) (by dsimp [fScanI]; omega) (by dsimp [fScanEnd]; omega)]
                      exact congrFun hidx₄ t
                    have hscan := progScanRange_spec (L := Lq) (R := min (Lq + 5) Rq)
                      hf3 hpc₈ (by omega) (by omega)
                      (by rw [hnat₈ rOne (by decide) (by decide),
                        hnat₄ rOne (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)]; exact hG.1.2.2.2.1)
                      (by rw [hnat₈ rBase (by decide) (by decide),
                        hnat₄ rBase (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)]; exact hG.1.2.2.2.2.1)
                      (by rw [hidx₈]; exact hG.2.1)
                      (by simp only [hm₈, hm₇, Mem.putNat,
                        Function.update_of_ne (by decide : fScanI ≠ fScanEnd), Function.update_self])
                      (by simp only [hm₈, Mem.putNat, Function.update_self])
                      (by rw [hnat₈ fA (by decide) (by decide),
                        hnat₄ fA (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)]; exact hA)
                      (by rw [hnat₈ fB (by decide) (by decide),
                        hnat₄ fB (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)]; exact hB)
                      (by rw [hnat₈ fC (by decide) (by decide),
                        hnat₄ fC (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)]; exact hC)
                      (by rw [hnat₈ fD (by decide) (by decide),
                        hnat₄ fD (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)]; exact hD)
                      (by rw [hreal₈, hreal₄ frR0 (Or.inl (by decide))]; exact hR0)
                      (by rw [hreal₈, hreal₄ frR1 (Or.inl (by decide))]; exact hR1)
                      (by rw [hreal₈, hreal₄ frR2 (Or.inl (by decide))]; exact hR2)
                      hab hbc hcd hdk
                    refine exec_mono hscan (by omega) ?_ (fun _ h => h)
                    intro mem ⟨hn9, hr9, htop5⟩
                    rw [hidx₈] at htop5
                    refine ⟨fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
                    · rw [hn9 x hx1 hx5 hx7, hnat₈ x hx5 hx6]
                      exact hnat₄ x hx1 hx2 hx3 hx4 hx5 hx6 hx7
                    · rw [hr9 x (by omega), hreal₈]; exact hreal₄ x hx
                    · rw [hn9 fBaseQ (by decide) (by decide) (by decide),
                        hnat₈ fBaseQ (by decide) (by decide)]; exact hBQ₄
                    · rw [hn9 fPtrY (by decide) (by decide) (by decide),
                        hnat₈ fPtrY (by decide) (by decide)]; exact hPY₄
                    · exact full_cell_top5_sufficient hG.2.1 (by omega)
                        (hG.2.2.2.2.2.2 p hp_lt q hq_lt_m hLq_lt_Rp)
                        (fun i hi1 hi2 =>
                          ⟨le_trans hFullX (hG.2.2.1 p hp_lt i
                             (by dsimp only [Lq, Lp, m] at hi1 ⊢; omega)
                             (by dsimp only [Rq, Lp, Rp, m] at hi2 ⊢; omega)).1,
                           le_trans hleMin' (hG.2.2.2.2.1 p hp_lt q hq_lt_m hLq_lt_Rp i hi1 hi2).1⟩)
                        htop5)
                  (fun hltMin s₆ hpc₆ hm₆ => by
                    have hbnd := embeds_ifRealLE_else hifMin
                    have hb1' := embeds_seq_left hbnd
                    have hb2' := embeds_seq_right hbnd
                    have hms6 : memOf s₆ = memOf s₄ := hm₆.trans hm₅
                    refine exec_mono (exec_seq (b₂ := 40 * m + 1) (exec_block (by rfl) hb1' hpc₆
                      (Q := fun mem =>
                        (∀ x, x ≠ fScanI → x ≠ fScanEnd → mem.natReg x = (memOf s₄).natReg x) ∧
                        mem.realReg = (memOf s₄).realReg ∧
                        mem.natReg fScanI = Lq ∧ mem.natReg fScanEnd = Rq) ?_) ?_)
                      (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
                    · have hZ₄ : (memOf s₄).natReg rZero = 0 := by
                        rw [hnat₄ rZero (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide)]; exact hG.1.2.2.1
                      set mb1 := (memOf s₄).putNat fScanI Lq
                      set mb2 := mb1.putNat fScanEnd Rq
                      have hs1 : instrMem k v target (.natAdd fScanI fBaseQ rZero) (memOf s₄) = mb1 := by
                        simp only [instrMem, hBQ₄, hZ₄, Nat.add_zero, mb1]
                      have hs2 : instrMem k v target (.natAdd fScanEnd fCellEnd rZero) mb1 = mb2 := by
                        simp only [instrMem, mb1, Mem.putNat,
                          Function.update_of_ne (by decide : fCellEnd ≠ fScanI),
                          Function.update_of_ne (by decide : rZero ≠ fScanI),
                          hCE₄, hZ₄, Nat.add_zero, mb2]
                      rw [hms6]; simp only [execBlock, hs1, hs2]
                      refine ⟨fun x hx1 hx2 => ?_, by simp only [mb2, mb1, Mem.putNat], ?_, ?_⟩
                      · simp only [mb2, mb1, Mem.putNat, Function.update_of_ne hx2, Function.update_of_ne hx1]
                      · simp only [mb2, mb1, Mem.putNat, Function.update_of_ne (by decide : fScanI ≠ fScanEnd),
                          Function.update_self]
                      · simp only [mb2, Mem.putNat, Function.update_self]
                    · intro s₇ hpc₇ ⟨hnat₇, hreal₇, hSI₇, hSE₇⟩
                      have hidx₇ : idxOf (memOf s₇) = idxOf m0 := by
                        funext t; dsimp only [idxOf]
                        rw [hnat₇ (100 + t) (by dsimp [fScanI]; omega) (by dsimp [fScanEnd]; omega)]
                        exact congrFun hidx₄ t
                      have hscan := progScanRange_spec (L := Lq) (R := Rq)
                        hb2' hpc₇ (le_of_lt hLq_lt_Rq) (by omega)
                        (by rw [hnat₇ rOne (by decide) (by decide),
                          hnat₄ rOne (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (by decide)]; exact hG.1.2.2.2.1)
                        (by rw [hnat₇ rBase (by decide) (by decide),
                          hnat₄ rBase (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (by decide)]; exact hG.1.2.2.2.2.1)
                        (by rw [hidx₇]; exact hG.2.1)
                        hSI₇ hSE₇
                        (by rw [hnat₇ fA (by decide) (by decide),
                          hnat₄ fA (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (by decide)]; exact hA)
                        (by rw [hnat₇ fB (by decide) (by decide),
                          hnat₄ fB (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (by decide)]; exact hB)
                        (by rw [hnat₇ fC (by decide) (by decide),
                          hnat₄ fC (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (by decide)]; exact hC)
                        (by rw [hnat₇ fD (by decide) (by decide),
                          hnat₄ fD (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) (by decide)]; exact hD)
                        (by rw [hreal₇, hreal₄ frR0 (Or.inl (by decide))]; exact hR0)
                        (by rw [hreal₇, hreal₄ frR1 (Or.inl (by decide))]; exact hR1)
                        (by rw [hreal₇, hreal₄ frR2 (Or.inl (by decide))]; exact hR2)
                        hab hbc hcd hdk
                      refine exec_mono hscan (by omega) ?_ (fun _ h => h)
                      intro mem ⟨hn8, hr8, hcell⟩
                      rw [hidx₇] at hcell
                      refine ⟨fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => ?_, fun x hx => ?_, ?_, ?_, hcell⟩
                      · rw [hn8 x hx1 hx5 hx7, hnat₇ x hx5 hx6]
                        exact hnat₄ x hx1 hx2 hx3 hx4 hx5 hx6 hx7
                      · rw [hr8 x (by omega), hreal₇]; exact hreal₄ x hx
                      · rw [hn8 fBaseQ (by decide) (by decide) (by decide),
                          hnat₇ fBaseQ (by decide) (by decide)]; exact hBQ₄
                      · rw [hn8 fPtrY (by decide) (by decide) (by decide),
                          hnat₇ fPtrY (by decide) (by decide)]; exact hPY₄))
                  (by rw [hm₅, hR1₄, hMin₄]) (fun _ h => h) (fun _ h => h))
              (fun hltMax s₅ hpc₅ hm₅ => by
                have hltMax' : maxYv < R1val := by rw [hR1₄, hMax₄] at hltMax; exact hltMax
                refine exec_empty hpc₅ ⟨fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => by
                  rw [hm₅]; exact hnat₄ x hx1 hx2 hx3 hx4 hx5 hx6 hx7,
                  fun x hx => by rw [hm₅]; exact hreal₄ x hx,
                  by rw [hm₅]; exact hBQ₄, by rw [hm₅]; exact hPY₄, ?_⟩
                intro i hi1 hi2
                right; right; right; right
                intro hall
                have hle := (hG.2.2.2.2.1 p hp_lt q hq_lt_m hLq_lt_Rp i hi1 hi2).2
                have h1 := hall 1
                linarith))
              (by
                rw [hR1₄, hMax₄]
                dsimp only [stepCost, isBnd]
                by_cases h1 : R1val ≤ maxYv
                · rw [if_pos h1]
                  by_cases h2 : R1val ≤ minYv
                  · rw [if_pos h2, if_neg (fun h => not_lt.mpr h2 h.1)]; omega
                  · rw [if_neg h2, if_pos ⟨lt_of_not_ge h2, h1⟩]; omega
                · rw [if_neg h1, if_neg (fun h => h1 h.2)]; omega) (fun _ h => h) (fun _ h => h)
          refine exec_mono (exec_seq (b₂ := 2) hbranch ?_)
            (by dsimp only [stepCost]; split_ifs <;> omega) (fun _ h => h) (fun _ h => h)
          intro s₅ hpc₅ ⟨hnat₅, hreal₅, hBQ₅, hPY₅, hcell₅⟩
          refine exec_block (by rfl) hb4 hpc₅ ?_
          have hM₅ : (memOf s₅).natReg fM = m := by
            rw [hnat₅ fM (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]
            exact hG.1.2.2.2.2.2.1
          have hFour₅ : (memOf s₅).natReg fFour = 4 := by
            rw [hnat₅ fFour (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)]
            exact hG.1.2.2.2.2.2.2.2.1
          have hs1 : instrMem k v target (.natAdd fBaseQ fBaseQ fM) (memOf s₅) =
              (memOf s₅).putNat fBaseQ (Lp + (q + 1) * m) := by
            simp only [instrMem, hBQ₅, hM₅]
            congr 1
          have hs2 : instrMem k v target (.natAdd fPtrY fPtrY fFour)
              ((memOf s₅).putNat fBaseQ (Lp + (q + 1) * m)) =
              ((memOf s₅).putNat fBaseQ (Lp + (q + 1) * m)).putNat fPtrY (100 + 4 * (p * m + (q + 1))) := by
            simp only [instrMem, Mem.putNat, Function.update_of_ne (by decide : fPtrY ≠ fBaseQ),
              Function.update_of_ne (by decide : fFour ≠ fBaseQ), hPY₅, hFour₅]
            congr 1
          let m6 := execBlock k v target [.natAdd fBaseQ fBaseQ fM, .natAdd fPtrY fPtrY fFour] (memOf s₅)
          have hnat₆ : ∀ x, m6.natReg x =
              if x = fPtrY then 100 + 4 * (p * m + (q + 1))
              else if x = fBaseQ then Lp + (q + 1) * m
              else (memOf s₅).natReg x := by
            intro x; simp only [m6, execBlock, hs1, hs2]; simp only [Mem.putNat, Function.update_apply]
          have hreal₆ : m6.realReg = (memOf s₅).realReg := by simp only [m6, execBlock, hs1, hs2]; rfl
          refine ⟨⟨fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => by
            rw [hnat₆, if_neg hx4, if_neg hx2]; exact hnat₅ x hx1 hx2 hx3 hx4 hx5 hx6 hx7,
            fun x hx => by rw [hreal₆]; exact hreal₅ x hx,
            ⟨q + 1, by omega, by rw [hnat₆]; simp, by rw [hnat₆]; simp, ?_⟩⟩, ?_⟩
          · intro i hi1 hi2
            by_cases hlt : i < Lq
            · exact hdone₂ i hi1 (by dsimp only [Lq] at hlt; omega)
            · exact hcell₅ i (by omega) hi2
          · dsimp only [Φq]
            rw [hnat₆, if_neg (by decide), if_pos rfl, hq_div (q + 1)]
            exact hdrop_ineq)
      (270 * m) s₁ hpc₁ hQ₁ hΦ₁
    refine exec_mono hwhile (by omega) ?_ (fun _ h => h)
    intro mem ⟨⟨hnat, hreal, q, _, hBQ', _, hdone⟩, hge, _⟩
    have hBE' : mem.natReg fBlockEnd = Rp := by
      rw [hnat fBlockEnd (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
      exact hBE
    have hfin : Rp ≤ Lp + q * m := by rw [hBQ', hBE'] at hge; exact hge
    refine ⟨hnat, hreal, fun i hi1 hi2 => hdone i hi1 (by omega)⟩

/-! ## Subprogram 6: Query All `x`-Blocks for Fixed `(a, b, c, d)` (`≤ 340 * m^2 + 30` steps) -/

def progQueryOne : Prog :=
  .seq progLoadRem
  (.seq (Prog.block [
    .natConst fBaseP 0,
    .natConst fPtrX 100,
    .natConst fRowPtrY 100
  ])
  (.whileNatLT fBaseP rK (
    .seq (progAddMin fBlockEnd fBaseP fSX rK)
    (.seq (Prog.block [
      .realLoad frMin fPtrX,
      .natAdd fAddr1 fPtrX rOne,
      .realLoad frMax fAddr1
    ])
    (.seq (.ifRealLE frR0 frMax
      (.ifRealLE frR0 frMin
        progQueryBlock
        (.seq (Prog.block [
          .natAdd fScanI fBaseP rZero,
          .natAdd fScanEnd fBlockEnd rZero
        ]) progScanRange))
      .empty)
    (Prog.block [
      .natAdd fBaseP fBaseP fSX,
      .natAdd fPtrX fPtrX fFour,
      .natAdd fRowPtrY fRowPtrY fFourM
    ]))))))

lemma progQueryOne_spec {big : List Instruction} {off k a b c d : ℕ}
    {v : ℕ → Vector} {target : Vector} {s : State}
    (hemb : Embeds big off progQueryOne) (hpc : s.pc = off)
    (hG : GridBuilt k v target (memOf s))
    (hA : (memOf s).natReg fA = a) (hB : (memOf s).natReg fB = b)
    (hC : (memOf s).natReg fC = c) (hD : (memOf s).natReg fD = d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdk : d < k) :
    let m := cubeCeil k
    Exec big off progQueryOne.len k v target s
      (fun mem =>
        (∀ x, x < 16 ∨ (34 ≤ x ∧ x ≤ 37) ∨ 100 ≤ x → mem.natReg x = (memOf s).natReg x) ∧
        (∀ x, x < 6 ∨ 100 ≤ x → mem.realReg x = (memOf s).realReg x) ∧
        (∀ e < k, NoValidFifth v target a b c d e))
      (CorrectAnswer big k 5 v target) (340 * m ^ 2 + 30) := by
  intro m
  classical
  let sx := m ^ 2
  have hm_pos : 1 ≤ m := cubeCeil_pos k
  have hsx_pos : 1 ≤ sx := Nat.one_le_pow 2 m hm_pos
  have hk_le_msx : k ≤ m * sx := by
    have h1 : k ≤ m ^ 3 := le_cubeCeil_cube k
    have h2 : m ^ 3 = m * sx := by dsimp only [sx]; ring
    omega
  have hemb1 := embeds_seq_left hemb
  have hemb23 := embeds_seq_right hemb
  have hemb2 := embeds_seq_left hemb23
  have hemb3 := embeds_seq_right hemb23
  let m0 := memOf s
  let R0val := target 0 - v a 0 - v b 0 - v c 0 - v d 0
  let R1val := target 1 - v a 1 - v b 1 - v c 1 - v d 1
  let R2val := target 2 - v a 2 - v b 2 - v c 2 - v d 2
  refine exec_mono (exec_seq (b₂ := 340 * m ^ 2 + 6)
    (progLoadRem_spec hemb1 hpc hA hB hC hD (by omega) (by omega) (by omega) hdk
      hG.1.2.2.2.2.2.2.2.2.2.2.2.1
      hG.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      hG.1.2.2.2.2.2.2.2.2.2.2.2.2.2) ?_)
    (by omega) (fun _ h => h) (fun _ h => h)
  intro s₁ hpc₁ ⟨hnat₁, hreal₁, hR0₁, hR1₁, hR2₁⟩
  let hasBndX : ℕ → Prop := fun p0 =>
    ∃ p' < m, p0 ≤ p' ∧ p' * sx < k ∧
      m0.realReg (100 + 4 * p') < R0val ∧
      R0val ≤ m0.realReg (100 + 4 * p' + 1)
  let PInv : Mem → Prop := fun mem =>
    (∀ x, x < 16 ∨ (34 ≤ x ∧ x ≤ 37) ∨ 100 ≤ x → mem.natReg x = m0.natReg x) ∧
    (∀ x, x < 6 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
    mem.realReg frR0 = R0val ∧ mem.realReg frR1 = R1val ∧ mem.realReg frR2 = R2val ∧
    (∃ p ≤ m, mem.natReg fBaseP = p * sx ∧ mem.natReg fPtrX = 100 + 4 * p ∧
      mem.natReg fRowPtrY = 100 + 4 * (p * m) ∧
      (∀ i, i < min (p * sx) k → NoValidFifth v target a b c d (idxOf m0 i)))
  let Φp : Mem → ℕ := fun mem =>
    let p := mem.natReg fBaseP / sx
    (m - p) * (300 * m) + if hasBndX p then 40 * sx else 0
  have hp_div : ∀ p, (p * sx) / sx = p := fun p => Nat.mul_div_cancel p (by omega)
  refine exec_mono (exec_seq (b₂ := 340 * m ^ 2 + 1)
    (exec_block (by rfl) hemb2 hpc₁ (Q := fun mem => PInv mem ∧ Φp mem ≤ 340 * m ^ 2) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · have hnat : ∀ x, (execBlock k v target
        [.natConst fBaseP 0, .natConst fPtrX 100, .natConst fRowPtrY 100] (memOf s₁)).natReg x =
        if x = fRowPtrY then 100 else if x = fPtrX then 100
        else if x = fBaseP then 0 else (memOf s₁).natReg x := by
      intro x; simp only [execBlock, instrMem, Mem.putNat, Function.update_apply]
    have hreal : (execBlock k v target
        [.natConst fBaseP 0, .natConst fPtrX 100, .natConst fRowPtrY 100] (memOf s₁)).realReg =
        (memOf s₁).realReg := by simp only [execBlock, instrMem, Mem.putNat]
    refine ⟨⟨fun x hx => by
      rw [hnat, if_neg (by dsimp [fRowPtrY]; omega), if_neg (by dsimp [fPtrX]; omega),
        if_neg (by dsimp [fBaseP]; omega), hnat₁],
      fun x hx => by rw [hreal]; exact hreal₁ x (by omega),
      by rw [hreal]; exact hR0₁, by rw [hreal]; exact hR1₁, by rw [hreal]; exact hR2₁,
      ⟨0, Nat.zero_le m, by rw [hnat]; simp, by rw [hnat]; simp, by rw [hnat]; simp,
        fun i hi => by omega⟩⟩, ?_⟩
    dsimp only [Φp]
    rw [hnat, if_neg (by decide), if_neg (by decide), if_pos rfl, Nat.zero_div, Nat.sub_zero]
    have hmul : m * (300 * m) = 300 * m ^ 2 := by ring
    dsimp only [sx]
    split_ifs <;> omega
  · intro s₂ hpc₂ ⟨hP₂, hΦ₂⟩
    have hwhile := exec_whileNatLT_potential (k := k) (v := v) (target := target)
      (H := CorrectAnswer big k 5 v target) (Inv := PInv) (Φ := Φp) hemb3
      (fun s₃ hpc₃ ⟨hnat₃, hreal₃, hR0₃, hR1₃, hR2₃, p, hple, hBP₃, hPX₃, hRY₃, hdone₃⟩ hlt₃ => by
        have hK₃ : (memOf s₃).natReg rK = k := by
          rw [hnat₃ rK (Or.inl (by decide))]; exact hG.1.1
        have hp_lt_k : p * sx < k := by rw [hBP₃, hK₃] at hlt₃; exact hlt₃
        have hp_lt_m : p < m := by
          have : p * sx < m * sx := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        let Lp := p * sx
        let Rp := min ((p + 1) * sx) k
        have hLp_add_sx : Lp + sx = (p + 1) * sx := by dsimp only [Lp]; ring
        have hLp_lt_Rp : Lp < Rp := by dsimp only [Rp, Lp]; omega
        have hRp_le_k : Rp ≤ k := Nat.min_le_right _ _
        have hlen_le_sx : Rp - Lp ≤ sx := by dsimp only [Rp, Lp]; omega
        have hΦ₃ : Φp (memOf s₃) = (m - p) * (300 * m) + if hasBndX p then 40 * sx else 0 := by
          dsimp only [Φp]; rw [hBP₃, hp_div p]
        have hbody := embeds_whileNatLT_body hemb3
        have hb1 := embeds_seq_left hbody
        have hb234 := embeds_seq_right hbody
        have hb2 := embeds_seq_left hb234
        have hb34 := embeds_seq_right hb234
        have hb3 := embeds_seq_left hb34
        have hb4 := embeds_seq_right hb34
        let minXv := m0.realReg (100 + 4 * p)
        let maxXv := m0.realReg (100 + 4 * p + 1)
        let isBnd : Prop := minXv < R0val ∧ R0val ≤ maxXv
        let stepCost : ℕ := if isBnd then 40 * sx + 20 else 270 * m + 20
        have hstep_le : 270 * m + 20 + 2 ≤ 300 * m := by omega
        have hdrop_ineq :
            ((m - (p + 1)) * (300 * m) + if hasBndX (p + 1) then 40 * sx else 0) + stepCost + 2 ≤
            Φp (memOf s₃) := by
          rw [hΦ₃]
          have hmul_sub : (m - p) * (300 * m) = (m - (p + 1)) * (300 * m) + 300 * m := by
            have : m - p = (m - (p + 1)) + 1 := by omega
            rw [this]; ring
          by_cases hB : isBnd
          · have hhas_p : hasBndX p := ⟨p, hp_lt_m, le_rfl, hp_lt_k, hB.1, hB.2⟩
            have hnot_p1 : ¬ hasBndX (p + 1) := by
              rintro ⟨p', hp'm, hp'ge, hp'lt, hmin', _⟩
              have hmono := hG.2.2.2.1 p p' (by omega) hp'lt
              linarith [hB.2]
            dsimp only [stepCost]
            rw [if_pos hB, if_pos hhas_p, if_neg hnot_p1, hmul_sub]
            omega
          · have himp : hasBndX (p + 1) → hasBndX p := by
              rintro ⟨p', h1, h2, h3, h4, h5⟩
              exact ⟨p', h1, by omega, h3, h4, h5⟩
            dsimp only [stepCost]
            rw [if_neg hB, hmul_sub]
            by_cases h1 : hasBndX (p + 1)
            · rw [if_pos h1, if_pos (himp h1)]; omega
            · rw [if_neg h1]
              by_cases h0 : hasBndX p
              · rw [if_pos h0]; omega
              · rw [if_neg h0]; omega
        refine ⟨stepCost, by omega, ?_⟩
        have hZero₃ : (memOf s₃).natReg rZero = 0 := by
          rw [hnat₃ rZero (Or.inl (by decide))]; exact hG.1.2.2.1
        have hSX₃ : (memOf s₃).natReg fSX = sx := by
          rw [hnat₃ fSX (Or.inl (by decide))]; exact hG.1.2.2.2.2.2.2.1
        refine exec_mono (exec_seq (b₂ := stepCost - 3)
          (progAddMin_spec hb1 hpc₃ (by decide) (by decide) hZero₃) ?_)
          (by dsimp only [stepCost]; split_ifs <;> omega) (fun _ h => h) (fun _ h => h)
        intro s₄ hpc₄ hm₄
        have hBE_val : min ((memOf s₃).natReg fBaseP + (memOf s₃).natReg fSX) ((memOf s₃).natReg rK) = Rp := by
          rw [hBP₃, hSX₃, hK₃]; dsimp only [Rp]; rw [hLp_add_sx]
        rw [hBE_val] at hm₄
        have hnat₄ : ∀ x, x < 16 ∨ (34 ≤ x ∧ x ≤ 37) ∨ 100 ≤ x → (memOf s₄).natReg x = m0.natReg x := by
          intro x hx
          simp only [hm₄, Mem.putNat, Function.update_of_ne (show x ≠ fBlockEnd by dsimp [fBlockEnd]; omega)]
          exact hnat₃ x hx
        have hreal₄ : (memOf s₄).realReg = (memOf s₃).realReg := by rw [hm₄]; rfl
        have hBP₄ : (memOf s₄).natReg fBaseP = Lp := by
          simp only [hm₄, Mem.putNat, Function.update_of_ne (by decide : fBaseP ≠ fBlockEnd)]; exact hBP₃
        have hBE₄ : (memOf s₄).natReg fBlockEnd = Rp := by
          simp only [hm₄, Mem.putNat, Function.update_self]
        have hPX₄ : (memOf s₄).natReg fPtrX = 100 + 4 * p := by
          simp only [hm₄, Mem.putNat, Function.update_of_ne (by decide : fPtrX ≠ fBlockEnd)]; exact hPX₃
        have hRY₄ : (memOf s₄).natReg fRowPtrY = 100 + 4 * (p * m) := by
          simp only [hm₄, Mem.putNat, Function.update_of_ne (by decide : fRowPtrY ≠ fBlockEnd)]; exact hRY₃
        have hOne₄ : (memOf s₄).natReg rOne = 1 := by
          rw [hnat₄ rOne (Or.inl (by decide))]; exact hG.1.2.2.2.1
        refine exec_mono (exec_seq (b₂ := stepCost - 6)
          (exec_block (by rfl) hb2 hpc₄
            (Q := fun mem =>
              (∀ x, x < 16 ∨ (34 ≤ x ∧ x ≤ 37) ∨ 100 ≤ x → mem.natReg x = m0.natReg x) ∧
              (∀ x, x < 6 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
              mem.realReg frR0 = R0val ∧ mem.realReg frR1 = R1val ∧ mem.realReg frR2 = R2val ∧
              mem.natReg fBaseP = Lp ∧ mem.natReg fBlockEnd = Rp ∧
              mem.natReg fPtrX = 100 + 4 * p ∧ mem.natReg fRowPtrY = 100 + 4 * (p * m) ∧
              mem.realReg frMin = minXv ∧ mem.realReg frMax = maxXv) ?_) ?_)
          (by simp only [List.length_cons, List.length_nil]; dsimp only [stepCost]; split_ifs <;> omega)
          (fun _ h => h) (fun _ h => h)
        · set ax0 := 100 + 4 * p
          set ax1 := 100 + 4 * p + 1
          set mb1 := (memOf s₄).putReal frMin minXv
          set mb2 := mb1.putNat fAddr1 ax1
          set mb3 := mb2.putReal frMax maxXv
          have hs1 : instrMem k v target (.realLoad frMin fPtrX) (memOf s₄) = mb1 := by
            simp only [instrMem, hPX₄, hreal₄, hreal₃ ax0 (Or.inr (by dsimp only [ax0]; omega)),
              mb1, minXv, ax0]
          have hs2 : instrMem k v target (.natAdd fAddr1 fPtrX rOne) mb1 = mb2 := by
            dsimp only [instrMem, mb2, ax1]
            rw [show mb1.natReg fPtrX = 100 + 4 * p from hPX₄,
                show mb1.natReg rOne = 1 from hOne₄]
          have hs3 : instrMem k v target (.realLoad frMax fAddr1) mb2 = mb3 := by
            simp only [instrMem, mb2, mb1, Mem.putNat, Mem.putReal, Function.update_self,
              Function.update_of_ne (show ax1 ≠ frMin by dsimp [frMin, ax1]; omega),
              hreal₄, hreal₃ ax1 (Or.inr (by dsimp only [ax1]; omega)), mb3, maxXv, ax1]
          have hblk : execBlock k v target
              [.realLoad frMin fPtrX, .natAdd fAddr1 fPtrX rOne, .realLoad frMax fAddr1] (memOf s₄) = mb3 := by
            simp only [execBlock, hs1, hs2, hs3]
          rw [hblk]
          refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (show x ≠ fAddr1 by dsimp [fAddr1]; omega)]
            exact hnat₄ x hx
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (show x ≠ frMax by dsimp [frMax]; omega),
              Function.update_of_ne (show x ≠ frMin by dsimp [frMin]; omega), hreal₄]
            exact hreal₃ x hx
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : frR0 ≠ frMax),
              Function.update_of_ne (by decide : frR0 ≠ frMin), hreal₄]; exact hR0₃
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : frR1 ≠ frMax),
              Function.update_of_ne (by decide : frR1 ≠ frMin), hreal₄]; exact hR1₃
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : frR2 ≠ frMax),
              Function.update_of_ne (by decide : frR2 ≠ frMin), hreal₄]; exact hR2₃
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : fBaseP ≠ fAddr1)]; exact hBP₄
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : fBlockEnd ≠ fAddr1)]; exact hBE₄
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : fPtrX ≠ fAddr1)]; exact hPX₄
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : fRowPtrY ≠ fAddr1)]; exact hRY₄
          · simp only [mb3, mb2, mb1, Mem.putNat, Mem.putReal,
              Function.update_of_ne (by decide : frMin ≠ frMax), Function.update_self]
          · simp only [mb3, Mem.putReal, Function.update_self]
        · intro s₅ hpc₅ ⟨hnat₅, hreal₅, hR0₅, hR1₅, hR2₅, hBP₅, hBE₅, hPX₅, hRY₅, hMin₅, hMax₅⟩
          have hidx₅ : idxOf (memOf s₅) = idxOf m0 := by
            funext t; dsimp only [idxOf]; exact hnat₅ (100 + t) (Or.inr (Or.inr (by omega)))
          let Qblk : Mem → Prop := fun mem =>
            (∀ x, x < 16 ∨ (34 ≤ x ∧ x ≤ 37) ∨ 100 ≤ x → mem.natReg x = m0.natReg x) ∧
            (∀ x, x < 6 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
            mem.realReg frR0 = R0val ∧ mem.realReg frR1 = R1val ∧ mem.realReg frR2 = R2val ∧
            mem.natReg fBaseP = Lp ∧ mem.natReg fPtrX = 100 + 4 * p ∧
            mem.natReg fRowPtrY = 100 + 4 * (p * m) ∧
            (∀ i, Lp ≤ i → i < Rp → NoValidFifth v target a b c d (idxOf m0 i))
          have hbranch := exec_mono (b₂ := stepCost - 9)
            (exec_ifRealLE (k := k) (v := v) (target := target) (Q := Qblk)
              (H := CorrectAnswer big k 5 v target) hb3 hpc₅
              (b₁ := if R0val ≤ minXv then 270 * m + 5 else 40 * sx + 5) (b₂ := 0)
              (fun hleMax s₆ hpc₆ hm₆ => by
                have hleMax' : R0val ≤ maxXv := by rw [hR0₅, hMax₅] at hleMax; exact hleMax
                have hifMin := embeds_ifRealLE_then hb3
                refine exec_mono (exec_ifRealLE hifMin hpc₆ (b₁ := 270 * m + 3) (b₂ := 40 * sx + 3)
                  (fun hleMin s₇ hpc₇ hm₇ => by
                    have hleMin' : R0val ≤ minXv := by rw [hm₆, hR0₅, hMin₅] at hleMin; exact hleMin
                    have hms7 : memOf s₇ = memOf s₅ := hm₇.trans hm₆
                    have hG₇ : GridBuilt k v target (memOf s₇) :=
                      gridBuilt_of_pres hG
                        (fun x hx => by rw [hms7]; exact hnat₅ x (by rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inr h)))
                        (fun x hx => by rw [hms7]; exact hreal₅ x hx)
                    have hqb := progQueryBlock_spec (p := p) (embeds_ifRealLE_then hifMin) hpc₇ hG₇
                      hp_lt_k (by rw [hms7]; exact hBP₅) (by rw [hms7]; exact hBE₅)
                      (by rw [hms7]; exact hPX₅) (by rw [hms7]; exact hRY₅)
                      (by rw [hms7, hnat₅ fA (Or.inr (Or.inl (by decide)))]; exact hA)
                      (by rw [hms7, hnat₅ fB (Or.inr (Or.inl (by decide)))]; exact hB)
                      (by rw [hms7, hnat₅ fC (Or.inr (Or.inl (by decide)))]; exact hC)
                      (by rw [hms7, hnat₅ fD (Or.inr (Or.inl (by decide)))]; exact hD)
                      (by rw [hms7]; exact hR0₅) (by rw [hms7]; exact hR1₅) (by rw [hms7]; exact hR2₅)
                      (by rw [hms7, hreal₅ (100 + 4 * p) (Or.inr (by omega))]; exact hleMin')
                      hab hbc hcd hdk
                    refine exec_mono hqb le_rfl ?_ (fun _ h => h)
                    intro mem ⟨hn8, hr8, hblk8⟩
                    rw [hms7, hidx₅] at hblk8
                    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hblk8⟩
                    · rw [hn8 x (by dsimp [fAddr1]; omega) (by dsimp [fBaseQ]; omega)
                        (by dsimp [fCellEnd]; omega) (by dsimp [fPtrY]; omega)
                        (by dsimp [fScanI]; omega) (by dsimp [fScanEnd]; omega)
                        (by dsimp [fE]; omega), hms7]
                      exact hnat₅ x hx
                    · rw [hr8 x (by omega), hms7]; exact hreal₅ x hx
                    · rw [hr8 frR0 (Or.inl (by decide)), hms7]; exact hR0₅
                    · rw [hr8 frR1 (Or.inl (by decide)), hms7]; exact hR1₅
                    · rw [hr8 frR2 (Or.inl (by decide)), hms7]; exact hR2₅
                    · rw [hn8 fBaseP (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), hms7]; exact hBP₅
                    · rw [hn8 fPtrX (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), hms7]; exact hPX₅
                    · rw [hn8 fRowPtrY (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), hms7]; exact hRY₅)
                  (fun _ s₇ hpc₇ hm₇ => by
                    have hbnd := embeds_ifRealLE_else hifMin
                    have hb1' := embeds_seq_left hbnd
                    have hb2' := embeds_seq_right hbnd
                    have hms7 : memOf s₇ = memOf s₅ := hm₇.trans hm₆
                    refine exec_mono (exec_seq (b₂ := 40 * sx + 1) (exec_block (by rfl) hb1' hpc₇
                      (Q := fun mem =>
                        (∀ x, x ≠ fScanI → x ≠ fScanEnd → mem.natReg x = (memOf s₅).natReg x) ∧
                        mem.realReg = (memOf s₅).realReg ∧
                        mem.natReg fScanI = Lp ∧ mem.natReg fScanEnd = Rp) ?_) ?_)
                      (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
                    · have hZ₅ : (memOf s₅).natReg rZero = 0 := by
                        rw [hnat₅ rZero (Or.inl (by decide))]; exact hG.1.2.2.1
                      set mb1 := (memOf s₅).putNat fScanI Lp
                      set mb2 := mb1.putNat fScanEnd Rp
                      have hs1 : instrMem k v target (.natAdd fScanI fBaseP rZero) (memOf s₅) = mb1 := by
                        simp only [instrMem, hBP₅, hZ₅, Nat.add_zero, mb1]
                      have hs2 : instrMem k v target (.natAdd fScanEnd fBlockEnd rZero) mb1 = mb2 := by
                        simp only [instrMem, mb1, Mem.putNat,
                          Function.update_of_ne (by decide : fBlockEnd ≠ fScanI),
                          Function.update_of_ne (by decide : rZero ≠ fScanI),
                          hBE₅, hZ₅, Nat.add_zero, mb2]
                      rw [hms7]; simp only [execBlock, hs1, hs2]
                      refine ⟨fun x hx1 hx2 => ?_, by simp only [mb2, mb1, Mem.putNat], ?_, ?_⟩
                      · simp only [mb2, mb1, Mem.putNat, Function.update_of_ne hx2, Function.update_of_ne hx1]
                      · simp only [mb2, mb1, Mem.putNat, Function.update_of_ne (by decide : fScanI ≠ fScanEnd),
                          Function.update_self]
                      · simp only [mb2, Mem.putNat, Function.update_self]
                    · intro s₈ hpc₈ ⟨hnat₈, hreal₈, hSI₈, hSE₈⟩
                      have hidx₈ : idxOf (memOf s₈) = idxOf m0 := by
                        funext t; dsimp only [idxOf]
                        rw [hnat₈ (100 + t) (by dsimp [fScanI]; omega) (by dsimp [fScanEnd]; omega)]
                        exact congrFun hidx₅ t
                      have hscan := progScanRange_spec (L := Lp) (R := Rp)
                        hb2' hpc₈ (le_of_lt hLp_lt_Rp) hRp_le_k
                        (by rw [hnat₈ rOne (by decide) (by decide), hnat₅ rOne (Or.inl (by decide))]; exact hG.1.2.2.2.1)
                        (by rw [hnat₈ rBase (by decide) (by decide), hnat₅ rBase (Or.inl (by decide))]; exact hG.1.2.2.2.2.1)
                        (by rw [hidx₈]; exact hG.2.1)
                        hSI₈ hSE₈
                        (by rw [hnat₈ fA (by decide) (by decide), hnat₅ fA (Or.inr (Or.inl (by decide)))]; exact hA)
                        (by rw [hnat₈ fB (by decide) (by decide), hnat₅ fB (Or.inr (Or.inl (by decide)))]; exact hB)
                        (by rw [hnat₈ fC (by decide) (by decide), hnat₅ fC (Or.inr (Or.inl (by decide)))]; exact hC)
                        (by rw [hnat₈ fD (by decide) (by decide), hnat₅ fD (Or.inr (Or.inl (by decide)))]; exact hD)
                        (by rw [hreal₈]; exact hR0₅) (by rw [hreal₈]; exact hR1₅) (by rw [hreal₈]; exact hR2₅)
                        hab hbc hcd hdk
                      refine exec_mono hscan (by omega) ?_ (fun _ h => h)
                      intro mem ⟨hn9, hr9, hblk9⟩
                      rw [hidx₈] at hblk9
                      refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hblk9⟩
                      · rw [hn9 x (by dsimp [fAddr1]; omega) (by dsimp [fScanI]; omega) (by dsimp [fE]; omega),
                          hnat₈ x (by dsimp [fScanI]; omega) (by dsimp [fScanEnd]; omega)]
                        exact hnat₅ x hx
                      · rw [hr9 x (by omega), hreal₈]; exact hreal₅ x hx
                      · rw [hr9 frR0 (Or.inl (by decide)), hreal₈]; exact hR0₅
                      · rw [hr9 frR1 (Or.inl (by decide)), hreal₈]; exact hR1₅
                      · rw [hr9 frR2 (Or.inl (by decide)), hreal₈]; exact hR2₅
                      · rw [hn9 fBaseP (by decide) (by decide) (by decide),
                          hnat₈ fBaseP (by decide) (by decide)]; exact hBP₅
                      · rw [hn9 fPtrX (by decide) (by decide) (by decide),
                          hnat₈ fPtrX (by decide) (by decide)]; exact hPX₅
                      · rw [hn9 fRowPtrY (by decide) (by decide) (by decide),
                          hnat₈ fRowPtrY (by decide) (by decide)]; exact hRY₅))
                  (by rw [hm₆, hR0₅, hMin₅]; split_ifs <;> omega) (fun _ h => h) (fun _ h => h))
              (fun hltMax s₆ hpc₆ hm₆ => by
                have hltMax' : maxXv < R0val := by rw [hR0₅, hMax₅] at hltMax; exact hltMax
                refine exec_empty hpc₆ ⟨fun x hx => by rw [hm₆]; exact hnat₅ x hx,
                  fun x hx => by rw [hm₆]; exact hreal₅ x hx,
                  by rw [hm₆]; exact hR0₅, by rw [hm₆]; exact hR1₅, by rw [hm₆]; exact hR2₅,
                  by rw [hm₆]; exact hBP₅, by rw [hm₆]; exact hPX₅, by rw [hm₆]; exact hRY₅, ?_⟩
                intro i hi1 hi2
                right; right; right; right
                intro hall
                have hle := (hG.2.2.1 p hp_lt_k i hi1 hi2).2
                have h0 := hall 0
                linarith))
              (by
                rw [hR0₅, hMax₅]
                dsimp only [stepCost, isBnd]
                by_cases h1 : R0val ≤ maxXv
                · rw [if_pos h1]
                  by_cases h2 : R0val ≤ minXv
                  · rw [if_pos h2, if_neg (fun h => not_lt.mpr h2 h.1)]; omega
                  · rw [if_neg h2, if_pos ⟨lt_of_not_ge h2, h1⟩]; omega
                · rw [if_neg h1, if_neg (fun h => h1 h.2)]; omega) (fun _ h => h) (fun _ h => h)
          refine exec_mono (exec_seq (b₂ := 3) hbranch ?_)
            (by dsimp only [stepCost]; split_ifs <;> omega) (fun _ h => h) (fun _ h => h)
          intro s₆ hpc₆ ⟨hnat₆, hreal₆, hR0₆, hR1₆, hR2₆, hBP₆, hPX₆, hRY₆, hblk₆⟩
          refine exec_block (by rfl) hb4 hpc₆ ?_
          have hSX₆ : (memOf s₆).natReg fSX = sx := by
            rw [hnat₆ fSX (Or.inl (by decide))]; exact hG.1.2.2.2.2.2.2.1
          have hFour₆ : (memOf s₆).natReg fFour = 4 := by
            rw [hnat₆ fFour (Or.inl (by decide))]; exact hG.1.2.2.2.2.2.2.2.1
          have hFourM₆ : (memOf s₆).natReg fFourM = 4 * m := by
            rw [hnat₆ fFourM (Or.inl (by decide))]; exact hG.1.2.2.2.2.2.2.2.2.1
          have hs1 : instrMem k v target (.natAdd fBaseP fBaseP fSX) (memOf s₆) =
              (memOf s₆).putNat fBaseP ((p + 1) * sx) := by
            simp only [instrMem, hBP₆, hSX₆]; congr 1
          have hs2 : instrMem k v target (.natAdd fPtrX fPtrX fFour)
              ((memOf s₆).putNat fBaseP ((p + 1) * sx)) =
              ((memOf s₆).putNat fBaseP ((p + 1) * sx)).putNat fPtrX (100 + 4 * (p + 1)) := by
            simp only [instrMem, Mem.putNat, Function.update_of_ne (by decide : fPtrX ≠ fBaseP),
              Function.update_of_ne (by decide : fFour ≠ fBaseP), hPX₆, hFour₆]; congr 1
          have hs3 : instrMem k v target (.natAdd fRowPtrY fRowPtrY fFourM)
              (((memOf s₆).putNat fBaseP ((p + 1) * sx)).putNat fPtrX (100 + 4 * (p + 1))) =
              ((((memOf s₆).putNat fBaseP ((p + 1) * sx)).putNat fPtrX (100 + 4 * (p + 1))).putNat
                fRowPtrY (100 + 4 * ((p + 1) * m))) := by
            simp only [instrMem, Mem.putNat,
              Function.update_of_ne (by decide : fRowPtrY ≠ fPtrX),
              Function.update_of_ne (by decide : fRowPtrY ≠ fBaseP),
              Function.update_of_ne (by decide : fFourM ≠ fPtrX),
              Function.update_of_ne (by decide : fFourM ≠ fBaseP), hRY₆, hFourM₆]
            have heq : 100 + 4 * (p * m) + 4 * m = 100 + 4 * ((p + 1) * m) := by ring
            rw [heq]
          let m7 := execBlock k v target
            [.natAdd fBaseP fBaseP fSX, .natAdd fPtrX fPtrX fFour, .natAdd fRowPtrY fRowPtrY fFourM] (memOf s₆)
          have hnat₇ : ∀ x, m7.natReg x =
              if x = fRowPtrY then 100 + 4 * ((p + 1) * m)
              else if x = fPtrX then 100 + 4 * (p + 1)
              else if x = fBaseP then (p + 1) * sx
              else (memOf s₆).natReg x := by
            intro x; simp only [m7, execBlock, hs1, hs2, hs3]; simp only [Mem.putNat, Function.update_apply]
          have hreal₇ : m7.realReg = (memOf s₆).realReg := by simp only [m7, execBlock, hs1, hs2, hs3]; rfl
          refine ⟨⟨fun x hx => by
            rw [hnat₇, if_neg (by dsimp [fRowPtrY]; omega), if_neg (by dsimp [fPtrX]; omega),
              if_neg (by dsimp [fBaseP]; omega)]
            exact hnat₆ x hx,
            fun x hx => by rw [hreal₇]; exact hreal₆ x hx,
            by rw [hreal₇]; exact hR0₆, by rw [hreal₇]; exact hR1₆, by rw [hreal₇]; exact hR2₆,
            ⟨p + 1, by omega, by rw [hnat₇]; simp, by rw [hnat₇]; simp, by rw [hnat₇]; simp, ?_⟩⟩, ?_⟩
          · intro i hi
            by_cases hlt : i < Lp
            · exact hdone₃ i (by dsimp only [Lp] at hlt; omega)
            · exact hblk₆ i (by omega) hi
          · dsimp only [Φp]
            rw [hnat₇, if_neg (by decide), if_neg (by decide), if_pos rfl, hp_div (p + 1)]
            exact hdrop_ineq)
      (340 * m ^ 2) s₂ hpc₂ hP₂ hΦ₂
    refine exec_mono hwhile (by omega) ?_ (fun _ h => h)
    intro mem ⟨⟨hnat, hreal, _, _, _, p, _, hBP', _, _, hdone⟩, hge, _⟩
    have hK' : mem.natReg rK = k := by rw [hnat rK (Or.inl (by decide))]; exact hG.1.1
    have hfin : k ≤ p * sx := by rw [hBP', hK'] at hge; exact hge
    refine ⟨hnat, hreal, fun e he => ?_⟩
    rcases isIdxPerm_surj hG.2.1 e he with ⟨pos, hpos, hval⟩
    rw [← hval]
    exact hdone pos (by omega)

/-! ## Subprogram 7: 4-Nested Quadruple Loops + Reject (`≤ 410 * (k + 1)^4 * m^2 + 5` steps) -/

def progGridQuery : Prog :=
  .seq (Prog.block [.natConst fA 0])
  (.seq (.whileNatLT fA rK
    (.seq (Prog.block [.natAdd fB fA rOne])
    (.seq (.whileNatLT fB rK
      (.seq (Prog.block [.natAdd fC fB rOne])
      (.seq (.whileNatLT fC rK
        (.seq (Prog.block [.natAdd fD fC rOne])
        (.seq (.whileNatLT fD rK
          (.seq progQueryOne
            (Prog.block [.natAdd fD fD rOne])))
        (Prog.block [.natAdd fC fC rOne]))))
      (Prog.block [.natAdd fB fB rOne]))))
    (Prog.block [.natAdd fA fA rOne]))))
  .reject)

lemma progGridQuery_spec {big : List Instruction} {off k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progGridQuery) (hpc : s.pc = off)
    (hG : GridBuilt k v target (memOf s)) :
    Exec big off progGridQuery.len k v target s (fun _ => False)
      (CorrectAnswer big k 5 v target) (410 * (k + 1) ^ 4 * (cubeCeil k) ^ 2 + 5) := by
  let m := cubeCeil k
  have hm_pos : 1 ≤ m := cubeCeil_pos k
  have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hemb1 := embeds_seq_left hemb
  have hemb23 := embeds_seq_right hemb
  have hemb2 := embeds_seq_left hemb23
  have hemb3 := embeds_seq_right hemb23
  let m0 := memOf s
  let InvA : Mem → Prop := fun mem =>
    (∀ x, x < 16 ∨ 100 ≤ x → mem.natReg x = m0.natReg x) ∧
    (∀ x, x < 6 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
    mem.natReg fA ≤ k ∧
    (∀ a' b' c' d', a' < mem.natReg fA → a' < b' → b' < c' → c' < d' → d' < k →
      ∀ e < k, NoValidFifth v target a' b' c' d' e)
  let Ba : ℕ := 410 * (k + 1) ^ 3 * m ^ 2
  have hBa_bound : 1 + (k * (Ba + 2) + 1) ≤ 410 * (k + 1) ^ 4 * m ^ 2 + 5 := by
    have h1 : (k + 1) ^ 4 = k * (k + 1) ^ 3 + (k + 1) ^ 3 := by ring
    have h2 : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow 3 (k + 1) (by omega)
    have h3 : 2 * k ≤ 410 * (k + 1) ^ 3 * m ^ 2 := by
      have : k ≤ (k + 1) ^ 3 := by
        have : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
        omega
      have : 2 * k ≤ 410 * (k + 1) ^ 3 := by omega
      exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have h4 : k * (Ba + 2) = k * Ba + 2 * k := by ring
    have h5 : k * Ba + 410 * (k + 1) ^ 3 * m ^ 2 = 410 * (k + 1) ^ 4 * m ^ 2 := by
      dsimp only [Ba]; rw [h1]; ring
    omega
  refine exec_mono (exec_seq (b₂ := k * (Ba + 2) + 1)
    (exec_block (by rfl) hemb1 hpc (Q := fun mem => InvA mem ∧ mem.natReg fA = 0) ?_) ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
  · have hblk : execBlock k v target [.natConst fA 0] m0 = m0.putNat fA 0 := rfl
    rw [hblk]
    refine ⟨⟨fun x hx => by simp only [Mem.putNat, Function.update_of_ne (show x ≠ fA by dsimp [fA]; omega)],
      fun _ _ => rfl, by simp only [Mem.putNat, Function.update_self]; exact Nat.zero_le k,
      fun a' _ _ _ ha' => by simp only [Mem.putNat, Function.update_self] at ha'; omega⟩,
      by simp only [Mem.putNat, Function.update_self]⟩
  · intro s₁ hpc₁ ⟨hIA₁, hA₁⟩
    have hK₁ : (memOf s₁).natReg rK = k := by rw [hIA₁.1 rK (Or.inl (by decide))]; exact hG.1.1
    refine exec_mono (exec_seq (b₂ := 0)
      (exec_whileNatLT_const (k := k) (v := v) (target := target)
        (H := CorrectAnswer big k 5 v target) (Inv := InvA)
        (M := fun mem => mem.natReg rK - mem.natReg fA) (cost := Ba) hemb2
        (fun sA hpcA ⟨hnatA, hrealA, hAle, hdoneA⟩ hltA => by
          set a := (memOf sA).natReg fA
          have hKA : (memOf sA).natReg rK = k := by rw [hnatA rK (Or.inl (by decide))]; exact hG.1.1
          have hOneA : (memOf sA).natReg rOne = 1 := by rw [hnatA rOne (Or.inl (by decide))]; exact hG.1.2.2.2.1
          have ha_lt : a < k := by rw [hKA] at hltA; exact hltA
          refine ⟨by omega, ?_⟩
          have hbodyA := embeds_whileNatLT_body hemb2
          have hA1 := embeds_seq_left hbodyA
          have hA23 := embeds_seq_right hbodyA
          have hA2 := embeds_seq_left hA23
          have hA3 := embeds_seq_right hA23
          let InvB : Mem → Prop := fun mem =>
            (∀ x, x < 16 ∨ 100 ≤ x → mem.natReg x = m0.natReg x) ∧
            (∀ x, x < 6 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
            mem.natReg fA = a ∧ a + 1 ≤ mem.natReg fB ∧ mem.natReg fB ≤ k ∧
            (∀ b' c' d', a < b' → b' < mem.natReg fB → b' < c' → c' < d' → d' < k →
              ∀ e < k, NoValidFifth v target a b' c' d' e)
          let Bb : ℕ := 400 * (k + 1) ^ 2 * m ^ 2
          have hBb_bound : 1 + (k * (Bb + 2) + 1) + 1 ≤ Ba := by
            have h1 : (k + 1) ^ 3 = k * (k + 1) ^ 2 + (k + 1) ^ 2 := by ring
            have h2 : k * Bb + 400 * (k + 1) ^ 2 * m ^ 2 = 400 * (k + 1) ^ 3 * m ^ 2 := by
              dsimp only [Bb]; rw [h1]; ring
            have h3 : 2 * k + 3 ≤ 10 * (k + 1) ^ 3 * m ^ 2 := by
              have : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow 3 (k + 1) (by omega)
              have : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
              have : 2 * k + 3 ≤ 10 * (k + 1) ^ 3 := by omega
              exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
            have h4 : k * (Bb + 2) = k * Bb + 2 * k := by ring
            have h5 : Ba = 400 * (k + 1) ^ 3 * m ^ 2 + 10 * (k + 1) ^ 3 * m ^ 2 := by dsimp only [Ba]; ring
            omega
          refine exec_mono (exec_seq (b₂ := k * (Bb + 2) + 2)
            (exec_block (by rfl) hA1 hpcA (Q := fun mem => InvB mem ∧ mem.natReg fB = a + 1) ?_) ?_)
            (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
          · have hblk : execBlock k v target [.natAdd fB fA rOne] (memOf sA) =
                (memOf sA).putNat fB (a + 1) := by simp only [execBlock, instrMem, hOneA]; rfl
            rw [hblk]
            refine ⟨⟨fun x hx => by
              simp only [Mem.putNat, Function.update_of_ne (show x ≠ fB by dsimp [fB]; omega)]
              exact hnatA x hx,
              fun x hx => hrealA x hx,
              by simp only [Mem.putNat, Function.update_of_ne (by decide : fA ≠ fB)]; rfl,
              by simp only [Mem.putNat, Function.update_self]; exact le_rfl,
              by simp only [Mem.putNat, Function.update_self]; omega,
              fun b' _ _ hb1 hb2 => by simp only [Mem.putNat, Function.update_self] at hb2; omega⟩,
              by simp only [Mem.putNat, Function.update_self]⟩
          · intro sB0 hpcB0 ⟨hIB0, hB0_eq⟩
            have hKB0 : (memOf sB0).natReg rK = k := by rw [hIB0.1 rK (Or.inl (by decide))]; exact hG.1.1
            refine exec_mono (exec_seq (b₂ := 1)
              (exec_mono (exec_whileNatLT_const (k := k) (v := v) (target := target)
                (H := CorrectAnswer big k 5 v target) (Inv := InvB)
                (M := fun mem => mem.natReg rK - mem.natReg fB) (cost := Bb) hA2
                (fun sB hpcB ⟨hnatB, hrealB, hAB, hBge, hBle, hdoneB⟩ hltB => by
                  set b := (memOf sB).natReg fB
                  have hKB : (memOf sB).natReg rK = k := by rw [hnatB rK (Or.inl (by decide))]; exact hG.1.1
                  have hOneB : (memOf sB).natReg rOne = 1 := by rw [hnatB rOne (Or.inl (by decide))]; exact hG.1.2.2.2.1
                  have hb_lt : b < k := by rw [hKB] at hltB; exact hltB
                  refine ⟨by omega, ?_⟩
                  have hbodyB := embeds_whileNatLT_body hA2
                  have hB1 := embeds_seq_left hbodyB
                  have hB23 := embeds_seq_right hbodyB
                  have hB2 := embeds_seq_left hB23
                  have hB3 := embeds_seq_right hB23
                  let InvC : Mem → Prop := fun mem =>
                    (∀ x, x < 16 ∨ 100 ≤ x → mem.natReg x = m0.natReg x) ∧
                    (∀ x, x < 6 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
                    mem.natReg fA = a ∧ mem.natReg fB = b ∧
                    b + 1 ≤ mem.natReg fC ∧ mem.natReg fC ≤ k ∧
                    (∀ c' d', b < c' → c' < mem.natReg fC → c' < d' → d' < k →
                      ∀ e < k, NoValidFifth v target a b c' d' e)
                  let Bc : ℕ := 390 * (k + 1) * m ^ 2
                  have hBc_bound : 1 + (k * (Bc + 2) + 1) + 1 ≤ Bb := by
                    have h1 : (k + 1) ^ 2 = k * (k + 1) + (k + 1) := by ring
                    have h2 : k * Bc + 390 * (k + 1) * m ^ 2 = 390 * (k + 1) ^ 2 * m ^ 2 := by
                      dsimp only [Bc]; rw [h1]; ring
                    have h3 : 2 * k + 3 ≤ 10 * (k + 1) ^ 2 * m ^ 2 := by
                      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
                      have : 2 * k + 3 ≤ 10 * (k + 1) ^ 2 := by omega
                      exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
                    have h4 : k * (Bc + 2) = k * Bc + 2 * k := by ring
                    have h5 : Bb = 390 * (k + 1) ^ 2 * m ^ 2 + 10 * (k + 1) ^ 2 * m ^ 2 := by dsimp only [Bb]; ring
                    omega
                  refine exec_mono (exec_seq (b₂ := k * (Bc + 2) + 2)
                    (exec_block (by rfl) hB1 hpcB (Q := fun mem => InvC mem ∧ mem.natReg fC = b + 1) ?_) ?_)
                    (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
                  · have hblk : execBlock k v target [.natAdd fC fB rOne] (memOf sB) =
                        (memOf sB).putNat fC (b + 1) := by simp only [execBlock, instrMem, hOneB]; rfl
                    rw [hblk]
                    refine ⟨⟨fun x hx => by
                      simp only [Mem.putNat, Function.update_of_ne (show x ≠ fC by dsimp [fC]; omega)]
                      exact hnatB x hx,
                      fun x hx => hrealB x hx,
                      by simp only [Mem.putNat, Function.update_of_ne (by decide : fA ≠ fC)]; exact hAB,
                      by simp only [Mem.putNat, Function.update_of_ne (by decide : fB ≠ fC)]; rfl,
                      by simp only [Mem.putNat, Function.update_self]; exact le_rfl,
                      by simp only [Mem.putNat, Function.update_self]; omega,
                      fun c' _ hc1 hc2 => by simp only [Mem.putNat, Function.update_self] at hc2; omega⟩,
                      by simp only [Mem.putNat, Function.update_self]⟩
                  · intro sC0 hpcC0 ⟨hIC0, hC0_eq⟩
                    have hKC0 : (memOf sC0).natReg rK = k := by rw [hIC0.1 rK (Or.inl (by decide))]; exact hG.1.1
                    refine exec_mono (exec_seq (b₂ := 1)
                      (exec_mono (exec_whileNatLT_const (k := k) (v := v) (target := target)
                        (H := CorrectAnswer big k 5 v target) (Inv := InvC)
                        (M := fun mem => mem.natReg rK - mem.natReg fC) (cost := Bc) hB2
                        (fun sC hpcC ⟨hnatC, hrealC, hAC, hBC, hCge, hCle, hdoneC⟩ hltC => by
                          set c := (memOf sC).natReg fC
                          have hKC : (memOf sC).natReg rK = k := by rw [hnatC rK (Or.inl (by decide))]; exact hG.1.1
                          have hOneC : (memOf sC).natReg rOne = 1 := by rw [hnatC rOne (Or.inl (by decide))]; exact hG.1.2.2.2.1
                          have hc_lt : c < k := by rw [hKC] at hltC; exact hltC
                          refine ⟨by omega, ?_⟩
                          have hbodyC := embeds_whileNatLT_body hB2
                          have hC1 := embeds_seq_left hbodyC
                          have hC23 := embeds_seq_right hbodyC
                          have hC2 := embeds_seq_left hC23
                          have hC3 := embeds_seq_right hC23
                          let InvD : Mem → Prop := fun mem =>
                            (∀ x, x < 16 ∨ 100 ≤ x → mem.natReg x = m0.natReg x) ∧
                            (∀ x, x < 6 ∨ 100 ≤ x → mem.realReg x = m0.realReg x) ∧
                            mem.natReg fA = a ∧ mem.natReg fB = b ∧ mem.natReg fC = c ∧
                            c + 1 ≤ mem.natReg fD ∧ mem.natReg fD ≤ k ∧
                            (∀ d', c < d' → d' < mem.natReg fD → ∀ e < k, NoValidFifth v target a b c d' e)
                          let Bd : ℕ := 340 * m ^ 2 + 31
                          have hBd_bound : 1 + (k * (Bd + 2) + 1) + 1 ≤ Bc := by
                            have h1 : Bd + 2 ≤ 380 * m ^ 2 := by dsimp only [Bd]; omega
                            have h2 : k * (Bd + 2) ≤ k * (380 * m ^ 2) := Nat.mul_le_mul_left k h1
                            have h3 : k * (380 * m ^ 2) + 3 ≤ 390 * (k + 1) * m ^ 2 := by
                              have : 380 * k * m ^ 2 + 3 ≤ (380 * k + 380) * m ^ 2 := by
                                have : (380 * k + 380) * m ^ 2 = 380 * k * m ^ 2 + 380 * m ^ 2 := by ring
                                omega
                              have : (380 * k + 380) * m ^ 2 ≤ 390 * (k + 1) * m ^ 2 := by
                                apply Nat.mul_le_mul_right; omega
                              have : k * (380 * m ^ 2) = 380 * k * m ^ 2 := by ring
                              omega
                            dsimp only [Bc]; omega
                          refine exec_mono (exec_seq (b₂ := k * (Bd + 2) + 2)
                            (exec_block (by rfl) hC1 hpcC (Q := fun mem => InvD mem ∧ mem.natReg fD = c + 1) ?_) ?_)
                            (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h) (fun _ h => h)
                          · have hblk : execBlock k v target [.natAdd fD fC rOne] (memOf sC) =
                                (memOf sC).putNat fD (c + 1) := by simp only [execBlock, instrMem, hOneC]; rfl
                            rw [hblk]
                            refine ⟨⟨fun x hx => by
                              simp only [Mem.putNat, Function.update_of_ne (show x ≠ fD by dsimp [fD]; omega)]
                              exact hnatC x hx,
                              fun x hx => hrealC x hx,
                              by simp only [Mem.putNat, Function.update_of_ne (by decide : fA ≠ fD)]; exact hAC,
                              by simp only [Mem.putNat, Function.update_of_ne (by decide : fB ≠ fD)]; exact hBC,
                              by simp only [Mem.putNat, Function.update_of_ne (by decide : fC ≠ fD)]; rfl,
                              by simp only [Mem.putNat, Function.update_self]; exact le_rfl,
                              by simp only [Mem.putNat, Function.update_self]; omega,
                              fun d' hd1 hd2 => by simp only [Mem.putNat, Function.update_self] at hd2; omega⟩,
                              by simp only [Mem.putNat, Function.update_self]⟩
                          · intro sD0 hpcD0 ⟨hID0, hD0_eq⟩
                            have hKD0 : (memOf sD0).natReg rK = k := by rw [hID0.1 rK (Or.inl (by decide))]; exact hG.1.1
                            refine exec_mono (exec_seq (b₂ := 1)
                              (exec_mono (exec_whileNatLT_const (k := k) (v := v) (target := target)
                                (H := CorrectAnswer big k 5 v target) (Inv := InvD)
                                (M := fun mem => mem.natReg rK - mem.natReg fD) (cost := Bd) hC2
                                (fun sD hpcD ⟨hnatD, hrealD, hAD, hBD, hCD, hDge, hDle, hdoneD⟩ hltD => by
                                  set d := (memOf sD).natReg fD
                                  have hKD : (memOf sD).natReg rK = k := by rw [hnatD rK (Or.inl (by decide))]; exact hG.1.1
                                  have hd_lt : d < k := by rw [hKD] at hltD; exact hltD
                                  refine ⟨by omega, ?_⟩
                                  have hbodyD := embeds_whileNatLT_body hC2
                                  have hD1 := embeds_seq_left hbodyD
                                  have hD2 := embeds_seq_right hbodyD
                                  have hGD : GridBuilt k v target (memOf sD) :=
                                    gridBuilt_of_pres hG hnatD hrealD
                                  have hq1 := progQueryOne_spec hD1 hpcD hGD hAD hBD hCD rfl
                                    (by omega) (by omega) (by omega) hd_lt
                                  refine exec_mono (exec_seq (b₂ := 1) hq1 ?_)
                                    (by dsimp only [Bd, m]; omega) (fun _ h => h) (fun _ h => h)
                                  intro sD1 hpcD1 ⟨hnatD1, hrealD1, hno5⟩
                                  have hOneD1 : (memOf sD1).natReg rOne = 1 := by
                                    rw [hnatD1 rOne (Or.inl (by decide)), hnatD rOne (Or.inl (by decide))]
                                    exact hG.1.2.2.2.1
                                  have hDD1 : (memOf sD1).natReg fD = d := by
                                    rw [hnatD1 fD (Or.inr (Or.inl (by decide)))]
                                  refine exec_block (by rfl) hD2 hpcD1 ?_
                                  have hblk : execBlock k v target [.natAdd fD fD rOne] (memOf sD1) =
                                      (memOf sD1).putNat fD (d + 1) := by
                                    simp only [execBlock, instrMem, hDD1, hOneD1]
                                  rw [hblk]
                                  refine ⟨⟨fun x hx => by
                                    simp only [Mem.putNat, Function.update_of_ne (show x ≠ fD by dsimp [fD]; omega)]
                                    rw [hnatD1 x (by rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inr h))]
                                    exact hnatD x hx,
                                    fun x hx => by simp only [Mem.putNat]; rw [hrealD1 x hx]; exact hrealD x hx,
                                    by simp only [Mem.putNat, Function.update_of_ne (by decide : fA ≠ fD)]
                                       rw [hnatD1 fA (Or.inr (Or.inl (by decide)))]; exact hAD,
                                    by simp only [Mem.putNat, Function.update_of_ne (by decide : fB ≠ fD)]
                                       rw [hnatD1 fB (Or.inr (Or.inl (by decide)))]; exact hBD,
                                    by simp only [Mem.putNat, Function.update_of_ne (by decide : fC ≠ fD)]
                                       rw [hnatD1 fC (Or.inr (Or.inl (by decide)))]; exact hCD,
                                    by simp only [Mem.putNat, Function.update_self]; omega,
                                    by simp only [Mem.putNat, Function.update_self]; omega,
                                    fun d' hd'1 hd'2 e he => by
                                      simp only [Mem.putNat, Function.update_self] at hd'2
                                      by_cases hdeq : d' = d
                                      · subst hdeq; exact hno5 e he
                                      · exact hdoneD d' hd'1 (by omega) e he⟩,
                                    by simp only [Mem.putNat, Function.update_self,
                                        Function.update_of_ne (by decide : rK ≠ fD)]
                                       rw [hnatD1 rK (Or.inl (by decide)), hKD]; omega⟩)
                                hpcD0 hID0) (b₂ := k * (Bd + 2) + 1)
                                (by rw [hD0_eq, hKD0]; have : k - (c + 1) ≤ k := Nat.sub_le _ _;
                                    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) 1)
                                (fun _ h => h) (fun _ h => h)) ?_)
                              (by omega) (fun _ h => h) (fun _ h => h)
                            intro sDfin hpcDfin ⟨⟨hnatDf, hrealDf, hADf, hBDf, hCDf, _, hDlef, hdoneDf⟩, hgeDf⟩
                            have hKDf : (memOf sDfin).natReg rK = k := by
                              rw [hnatDf rK (Or.inl (by decide))]; exact hG.1.1
                            have hDf_eq : (memOf sDfin).natReg fD = k := by omega
                            have hOneDf : (memOf sDfin).natReg rOne = 1 := by
                              rw [hnatDf rOne (Or.inl (by decide))]; exact hG.1.2.2.2.1
                            refine exec_block (by rfl) hC3 hpcDfin ?_
                            have hblk : execBlock k v target [.natAdd fC fC rOne] (memOf sDfin) =
                                (memOf sDfin).putNat fC (c + 1) := by
                              simp only [execBlock, instrMem, hCDf, hOneDf]
                            rw [hblk]
                            refine ⟨⟨fun x hx => by
                              simp only [Mem.putNat, Function.update_of_ne (show x ≠ fC by dsimp [fC]; omega)]
                              exact hnatDf x hx,
                              fun x hx => hrealDf x hx,
                              by simp only [Mem.putNat, Function.update_of_ne (by decide : fA ≠ fC)]; exact hADf,
                              by simp only [Mem.putNat, Function.update_of_ne (by decide : fB ≠ fC)]; exact hBDf,
                              by simp only [Mem.putNat, Function.update_self]; omega,
                              by simp only [Mem.putNat, Function.update_self]; omega,
                              fun c' d' hc'1 hc'2 hcd' hd'k e he => by
                                simp only [Mem.putNat, Function.update_self] at hc'2
                                by_cases hceq : c' = c
                                · subst hceq; exact hdoneDf d' hcd' (by omega) e he
                                · exact hdoneC c' d' hc'1 (by omega) hcd' hd'k e he⟩,
                              by simp only [Mem.putNat, Function.update_self,
                                  Function.update_of_ne (by decide : rK ≠ fC), hKDf, hKC]; omega⟩)
                        hpcC0 hIC0) (b₂ := k * (Bc + 2) + 1)
                        (by rw [hC0_eq, hKC0]; have : k - (b + 1) ≤ k := Nat.sub_le _ _;
                            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) 1)
                        (fun _ h => h) (fun _ h => h)) ?_)
                      (by omega) (fun _ h => h) (fun _ h => h)
                    intro sCfin hpcCfin ⟨⟨hnatCf, hrealCf, hACf, hBCf, _, hClef, hdoneCf⟩, hgeCf⟩
                    have hKCf : (memOf sCfin).natReg rK = k := by
                      rw [hnatCf rK (Or.inl (by decide))]; exact hG.1.1
                    have hCf_eq : (memOf sCfin).natReg fC = k := by omega
                    have hOneCf : (memOf sCfin).natReg rOne = 1 := by
                      rw [hnatCf rOne (Or.inl (by decide))]; exact hG.1.2.2.2.1
                    refine exec_block (by rfl) hB3 hpcCfin ?_
                    have hblk : execBlock k v target [.natAdd fB fB rOne] (memOf sCfin) =
                        (memOf sCfin).putNat fB (b + 1) := by
                      simp only [execBlock, instrMem, hBCf, hOneCf]
                    rw [hblk]
                    refine ⟨⟨fun x hx => by
                      simp only [Mem.putNat, Function.update_of_ne (show x ≠ fB by dsimp [fB]; omega)]
                      exact hnatCf x hx,
                      fun x hx => hrealCf x hx,
                      by simp only [Mem.putNat, Function.update_of_ne (by decide : fA ≠ fB)]; exact hACf,
                      by simp only [Mem.putNat, Function.update_self]; omega,
                      by simp only [Mem.putNat, Function.update_self]; omega,
                      fun b' c' d' hb'1 hb'2 hbc' hcd' hd'k e he => by
                        simp only [Mem.putNat, Function.update_self] at hb'2
                        by_cases hbeq : b' = b
                        · subst hbeq; exact hdoneCf c' d' hbc' (by omega) hcd' hd'k e he
                        · exact hdoneB b' c' d' hb'1 (by omega) hbc' hcd' hd'k e he⟩,
                      by simp only [Mem.putNat, Function.update_self,
                          Function.update_of_ne (by decide : rK ≠ fB), hKCf, hKB]; omega⟩)
                hpcB0 hIB0) (b₂ := k * (Bb + 2) + 1)
                (by rw [hB0_eq, hKB0]; have : k - (a + 1) ≤ k := Nat.sub_le _ _;
                    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) 1)
                (fun _ h => h) (fun _ h => h)) ?_)
              (by omega) (fun _ h => h) (fun _ h => h)
            intro sBfin hpcBfin ⟨⟨hnatBf, hrealBf, hABf, _, hBlef, hdoneBf⟩, hgeBf⟩
            have hKBf : (memOf sBfin).natReg rK = k := by
              rw [hnatBf rK (Or.inl (by decide))]; exact hG.1.1
            have hBf_eq : (memOf sBfin).natReg fB = k := by omega
            have hOneBf : (memOf sBfin).natReg rOne = 1 := by
              rw [hnatBf rOne (Or.inl (by decide))]; exact hG.1.2.2.2.1
            refine exec_block (by rfl) hA3 hpcBfin ?_
            have hblk : execBlock k v target [.natAdd fA fA rOne] (memOf sBfin) =
                (memOf sBfin).putNat fA (a + 1) := by
              simp only [execBlock, instrMem, hABf, hOneBf]
            rw [hblk]
            refine ⟨⟨fun x hx => by
              simp only [Mem.putNat, Function.update_of_ne (show x ≠ fA by dsimp [fA]; omega)]
              exact hnatBf x hx,
              fun x hx => hrealBf x hx,
              by simp only [Mem.putNat, Function.update_self]; omega,
              fun a' b' c' d' ha'1 hab' hbc' hcd' hd'k e he => by
                simp only [Mem.putNat, Function.update_self] at ha'1
                by_cases haeq : a' = a
                · subst haeq; exact hdoneBf b' c' d' hab' (by omega) hbc' hcd' hd'k e he
                · exact hdoneA a' b' c' d' (by omega) hab' hbc' hcd' hd'k e he⟩,
              by simp only [Mem.putNat, Function.update_self,
                  Function.update_of_ne (by decide : rK ≠ fA), hKBf, hKA]; omega⟩)
        hpc₁ hIA₁) ?_)
      (by rw [hA₁, hK₁]; simp) (fun _ h => h) (fun _ h => h)
    intro sAfin hpcAfin ⟨⟨hnatAf, _, hAlef, hdoneAf⟩, hgeAf⟩
    have hKAf : (memOf sAfin).natReg rK = k := by
      rw [hnatAf rK (Or.inl (by decide))]; exact hG.1.1
    have hAf_eq : (memOf sAfin).natReg fA = k := by omega
    refine exec_reject hemb3 hpcAfin ?_
    intro hex
    rcases exists_valid_iff_isComb.mp hex with ⟨g, hgComb, hgSum⟩
    have h01 : g 0 < g 1 := hgComb.1 (by decide)
    have h12 : g 1 < g 2 := hgComb.1 (by decide)
    have h23 : g 2 < g 3 := hgComb.1 (by decide)
    have h34 : g 3 < g 4 := hgComb.1 (by decide)
    have h4k : g 4 < k := hgComb.2 4
    have hnv := hdoneAf (g 0) (g 1) (g 2) (g 3) (by omega) h01 h12 h23 (by omega) (g 4) h4k
    rcases hnv with h | h | h | h | hns
    · omega
    · omega
    · omega
    · omega
    · apply hns
      intro ax
      have := hgSum ax
      rw [Fin.sum_univ_five] at this
      exact this

/-! ## Complete `n = 5` Subquintic Program `progFive` -/

def progFive : Prog :=
  .seq progGridBuild progGridQuery

lemma progFive_spec {big : List Instruction} {off k : ℕ} {v : ℕ → Vector}
    {target : Vector} {s : State}
    (hemb : Embeds big off progFive) (hpc : s.pc = off)
    (hK : (memOf s).natReg rK = k) (hN : (memOf s).natReg rN = 5)
    (hZ : (memOf s).natReg rZero = 0) (hRZ : (memOf s).realReg rrZero = 0) :
    Exec big off progFive.len k v target s (fun _ => False)
      (CorrectAnswer big k 5 v target)
      (600 * ((k + 1) ^ 2 + (k + 1) ^ 4 * (cubeCeil k) ^ 2) + 100) := by
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  have hbuild := progGridBuild_spec (v := v) (target := target) (H := CorrectAnswer big k 5 v target)
    hemb1 hpc hK hN hZ hRZ
  refine exec_mono (exec_seq (b₂ := 410 * (k + 1) ^ 4 * (cubeCeil k) ^ 2 + 5) hbuild ?_)
    (by
      have hmul : 410 * (k + 1) ^ 4 * (cubeCeil k) ^ 2 = 410 * ((k + 1) ^ 4 * (cubeCeil k) ^ 2) := by ring
      omega) (fun _ h => h) (fun _ h => h)
  intro s₁ hpc₁ hG₁
  exact progGridQuery_spec hemb2 hpc₁ hG₁

/-! ## Unified Program `progMain` and Subquintic `o(k^5)` Bound -/

/-- Dispatch `n = 5` to the `O(k^(14/3))` 2D-grid solver `progFive`, and every other `n`
    to the general lexicographic combination enumerator `progGeneral`. -/
def progMain : Prog :=
  .seq (Prog.block [.natConst fFive 5])
    (Prog.ifNatEq rN fFive progFive progGeneral)

/-- Explicit worst-case step bound for `n = 5`. -/
noncomputable def gFive (k : ℕ) : ℕ :=
  600 * ((k + 1) ^ 2 + (k + 1) ^ 4 * (cubeCeil k) ^ 2) + 110

lemma gFive_le_mul {k : ℕ} (hk : 1 ≤ k) :
    gFive k ≤ 12500 * k ^ 4 * (cubeCeil k) ^ 2 := by
  have hm_pos : 1 ≤ cubeCeil k := cubeCeil_pos k
  have hm2_pos : 1 ≤ (cubeCeil k) ^ 2 := Nat.one_le_pow 2 (cubeCeil k) hm_pos
  have hk4_pos : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k hk
  have h1 : k + 1 ≤ 2 * k := by omega
  have h2 : (k + 1) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left h1 2
  have h4 : (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left h1 4
  have hk2_le_k4 : k ^ 2 ≤ k ^ 4 := by
    have : k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 k hk)
    have hpow : k ^ 2 * k ^ 2 = k ^ 4 := by ring
    omega
  have h2' : (k + 1) ^ 2 ≤ 4 * k ^ 4 := by
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have h4' : (k + 1) ^ 4 ≤ 16 * k ^ 4 := by
    have : (2 * k) ^ 4 = 16 * k ^ 4 := by ring
    omega
  have ha : (k + 1) ^ 2 ≤ 4 * (k ^ 4 * (cubeCeil k) ^ 2) := by
    have := le_trans h2' (Nat.le_mul_of_pos_right _ hm2_pos)
    have hmul : 4 * k ^ 4 * (cubeCeil k) ^ 2 = 4 * (k ^ 4 * (cubeCeil k) ^ 2) := by ring
    omega
  have hb : (k + 1) ^ 4 * (cubeCeil k) ^ 2 ≤ 16 * (k ^ 4 * (cubeCeil k) ^ 2) := by
    have := Nat.mul_le_mul_right ((cubeCeil k) ^ 2) h4'
    have hmul : 16 * k ^ 4 * (cubeCeil k) ^ 2 = 16 * (k ^ 4 * (cubeCeil k) ^ 2) := by ring
    omega
  have hc : 110 ≤ 110 * (k ^ 4 * (cubeCeil k) ^ 2) := by
    have : 1 ≤ k ^ 4 * (cubeCeil k) ^ 2 := Nat.mul_le_mul hk4_pos hm2_pos
    omega
  dsimp only [gFive]
  have hmul : 12500 * k ^ 4 * (cubeCeil k) ^ 2 = 12500 * (k ^ 4 * (cubeCeil k) ^ 2) := by ring
  omega

lemma gFive_isLittleO :
    (fun k : ℕ => (gFive k : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ) ^ 5) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  rcases exists_nat_gt ((64 * (12500 : ℝ) ^ 3) / c ^ 3) with ⟨N0, hN0⟩
  refine ⟨max 1 N0, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 N0) hk
  have hkN : N0 ≤ k := le_trans (le_max_right 1 N0) hk
  have hbase : gFive k ≤ 12500 * k ^ 4 * (cubeCeil k) ^ 2 := gFive_le_mul hk1
  have hcube_nat : (gFive k) ^ 3 ≤ 64 * 12500 ^ 3 * k ^ 14 := by
    have h1 : (gFive k) ^ 3 ≤ (12500 * k ^ 4 * (cubeCeil k) ^ 2) ^ 3 :=
      Nat.pow_le_pow_left hbase 3
    have h2 : (12500 * k ^ 4 * (cubeCeil k) ^ 2) ^ 3 =
        12500 ^ 3 * k ^ 12 * ((cubeCeil k) ^ 3) ^ 2 := by ring
    have hm3 : (cubeCeil k) ^ 3 ≤ 8 * k := cubeCeil_cube_le_eight_mul hk1
    have hm6 : ((cubeCeil k) ^ 3) ^ 2 ≤ (8 * k) ^ 2 := Nat.pow_le_pow_left hm3 2
    have h3 : 12500 ^ 3 * k ^ 12 * ((cubeCeil k) ^ 3) ^ 2 ≤
        12500 ^ 3 * k ^ 12 * (8 * k) ^ 2 := Nat.mul_le_mul_left _ hm6
    have h4 : 12500 ^ 3 * k ^ 12 * (8 * k) ^ 2 = 64 * 12500 ^ 3 * k ^ 14 := by ring
    omega
  have hcube_real : ((gFive k : ℝ)) ^ 3 ≤ (64 * (12500 : ℝ) ^ 3) * (k : ℝ) ^ 14 := by
    have hcast : (((gFive k) ^ 3 : ℕ) : ℝ) ≤ ((64 * 12500 ^ 3 * k ^ 14 : ℕ) : ℝ) := by
      exact_mod_cast hcube_nat
    push_cast at hcast
    linarith
  have hc3_pos : 0 < c ^ 3 := pow_pos hc 3
  have hk_gt : (64 * (12500 : ℝ) ^ 3) / c ^ 3 < (k : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast hkN)
  have hconst_le : 64 * (12500 : ℝ) ^ 3 ≤ c ^ 3 * (k : ℝ) := by
    have := (div_lt_iff₀ hc3_pos).mp hk_gt
    linarith
  have hpow_le : ((gFive k : ℝ)) ^ 3 ≤ (c * (k : ℝ) ^ 5) ^ 3 := by
    have hnn : 0 ≤ (k : ℝ) ^ 14 := by positivity
    calc ((gFive k : ℝ)) ^ 3
        ≤ (64 * (12500 : ℝ) ^ 3) * (k : ℝ) ^ 14 := hcube_real
      _ ≤ (c ^ 3 * (k : ℝ)) * (k : ℝ) ^ 14 := mul_le_mul_of_nonneg_right hconst_le hnn
      _ = (c * (k : ℝ) ^ 5) ^ 3 := by ring
  have hle : (gFive k : ℝ) ≤ c * (k : ℝ) ^ 5 :=
    le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow_le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hle

lemma main_proof :
    ∃ (prog : List Instruction) (g : ℕ → ℕ),
      (fun k : ℕ => (g k : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ) ^ 5) ∧
      ∀ (k n : ℕ) (v : ℕ → Vector) (target : Vector), ∃ t : ℕ,
        (n = 5 → t ≤ g k) ∧
        CorrectAnswer prog k n v target ((step prog k v target)^[t] (start k n)) := by
  let big := progMain.compile 0
  refine ⟨big, gFive, gFive_isLittleO, ?_⟩
  intro k n v target
  have hemb : Embeds big 0 progMain := embeds_compile progMain
  have hemb1 := embeds_seq_left hemb
  have hemb2 := embeds_seq_right hemb
  have hpc0 : (start k n).pc = 0 := rfl
  have hstep1 : Exec big 0 (Prog.block [.natConst fFive 5]).len k v target (start k n)
      (fun mem =>
        mem.natReg rK = k ∧ mem.natReg rN = n ∧ mem.natReg rZero = 0 ∧
        mem.natReg fFive = 5 ∧ mem.realReg rrZero = 0)
      (CorrectAnswer big k n v target) 1 := by
    refine exec_block (by rfl) hemb1 hpc0 ?_
    simp only [execBlock, instrMem, memOf, start, Mem.putNat, Function.update_apply]
    exact ⟨by simp, by simp, by simp, by simp, trivial⟩
  by_cases hn : n = 5
  · subst hn
    have hrun : Exec big 0 progMain.len k v target (start k 5) (fun _ => False)
        (CorrectAnswer big k 5 v target) (gFive k) := by
      refine exec_mono (exec_seq (b₂ := 600 * ((k + 1) ^ 2 + (k + 1) ^ 4 * (cubeCeil k) ^ 2) + 104)
        hstep1 ?_) (by dsimp only [gFive]; omega) (fun _ h => h) (fun _ h => h)
      intro s₁ hpc₁ ⟨hK₁, hN₁, hZ₁, hF₁, hRZ₁⟩
      refine exec_mono (exec_ifNatEq hemb2 hpc₁
        (bThen := 600 * ((k + 1) ^ 2 + (k + 1) ^ 4 * (cubeCeil k) ^ 2) + 100) (bElse := 0)
        (fun _ s₂ hpc₂ hm₂ =>
          progFive_spec (embeds_ifNatLE_then (embeds_ifNatLE_then hemb2)) hpc₂
            (by rw [hm₂]; exact hK₁) (by rw [hm₂]; exact hN₁)
            (by rw [hm₂]; exact hZ₁) (by rw [hm₂]; exact hRZ₁))
        (fun hne _ _ _ _ _ => absurd (by rw [hN₁, hF₁]) hne))
        (by rw [hN₁, hF₁]; simp) (fun _ h => h) (fun _ h => h)
    rcases hrun with ⟨t, ht, hres⟩
    rcases hres with ⟨_, hfalse⟩ | hcorr
    · exact False.elim hfalse
    · exact ⟨t, fun _ => ht, hcorr⟩
  · have hrun : ExecU big 0 progMain.len k v target (start k n) (fun _ => False)
        (CorrectAnswer big k n v target) := by
      refine execU_seq (execU_of_exec hstep1) ?_
      intro s₁ hpc₁ ⟨hK₁, hN₁, hZ₁, hF₁, hRZ₁⟩
      have hinner_emb := embeds_ifNatLE_then hemb2
      have helse_outer := embeds_ifNatLE_else hemb2
      have helse_inner := embeds_ifNatLE_else hinner_emb
      refine execU_ifNatLE hemb2 hpc₁
        (fun hle s₂ hpc₂ hm₂ =>
          execU_ifNatLE hinner_emb hpc₂
            (fun hge _ _ _ => by
              rw [hN₁, hF₁] at hle
              rw [hm₂, hN₁, hF₁] at hge
              exact absurd (le_antisymm hle hge) hn)
            (fun _ s₃ hpc₃ hm₃ =>
              progGeneral_spec helse_inner hpc₃
                (by rw [hm₃, hm₂]; exact hK₁) (by rw [hm₃, hm₂]; exact hN₁)
                (by rw [hm₃, hm₂]; exact hZ₁) (by rw [hm₃, hm₂]; exact hRZ₁)))
        (fun _ s₂ hpc₂ hm₂ =>
          progGeneral_spec helse_outer hpc₂
            (by rw [hm₂]; exact hK₁) (by rw [hm₂]; exact hN₁)
            (by rw [hm₂]; exact hZ₁) (by rw [hm₂]; exact hRZ₁))
    rcases hrun with ⟨_, t, _, hres⟩
    rcases hres with ⟨_, hfalse⟩ | hcorr
    · exact False.elim hfalse
    · exact ⟨t, fun h => absurd h hn, hcorr⟩

end MO198895

theorem OMA.solution : type_of% @OMA.S_mo_198895.main := MO198895.main_proof
