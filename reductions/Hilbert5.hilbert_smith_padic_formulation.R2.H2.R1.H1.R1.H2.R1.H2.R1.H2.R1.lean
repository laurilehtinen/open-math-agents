import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Model.LiftingPairAux
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber LiftComplex

noncomputable section

namespace KaroubiFiltration

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A}

theorem exists_quotPoincare_of_supportedIn {M : ℤ} (lo : ℤ) (hlo : 0 ≤ lo)
    (P : LTheory.SymPoincare F.quot.inv M) (hp : ∀ r, lo ≤ r → r ≤ M → P.p.f r = 𝟙 _)
    (hs : LTheory.SupportedIn P.p lo M) :
    ∃ L : F.QuotPoincare M, LTheory.SupportedIn L.p lo M ∧ (∀ r, lo ≤ r → r ≤ M → L.p.f r = 𝟙 _) ∧
      Nonempty (LTheory.SymPoincare.HomotopyIsometry L.toQuot P) := by
  have hp0 : ∀ r, ¬ (lo ≤ r ∧ r ≤ M) → P.p.f r = 0 := fun r h ↦ hs r (by omega)
  obtain ⟨C'', φ'', e, hsym, hconj, hd, hφ0⟩ := F.exists_strictLift (LiftComplex.karTrunc P.p P.p_idem)
    (Compression.dualHom F.quot.inv M (LiftComplex.karTruncTo P.p P.p_idem) ≫ P.φ ≫ LiftComplex.karTruncTo P.p P.p_idem)
    (P.symm.conj (LiftComplex.karTruncTo P.p P.p_idem)) M
    (fun i k h ↦ by rw [karTrunc_d, hp0 i (by omega), zero_comp])
  have hd' : ∀ i k, ¬ (lo ≤ i ∧ i ≤ M ∧ lo ≤ k ∧ k ≤ M) → C''.d i k = 0 := fun i k h ↦ hd i k (by
    rw [karTrunc_d]
    by_cases hi : lo ≤ i ∧ i ≤ M
    · rw [P.p.comm, hp0 k (by omega), comp_zero]
    · rw [hp0 i hi, zero_comp])
  set τ := LiftComplex.degTrunc C'' lo M hd'
  have hkar : Compression.dualHom A.inv M τ ≫ φ'' ≫ τ = φ'' := by
    ext r
    simp only [comp_f, dualHom_f]
    by_cases h : (lo ≤ r ∧ r ≤ M) ∧ (lo ≤ M - r ∧ M - r ≤ M)
    · rw [degTrunc_f_of_mem hd' h.1, degTrunc_f_of_mem hd' h.2]
      erw [A.inv.star_id]
      rw [id_comp, comp_id]
    · rw [hφ0 r, zero_comp, comp_zero]
      simp only [comp_f, dualHom_f, karTruncTo_f]
      rcases not_and_or.mp h with h | h
      · rw [hp0 r h, comp_zero, comp_zero]
      · rw [hp0 (M - r) h, Compression.StrictInvolution.star_zero, zero_comp]
  have hτ : ∀ r, F.proj.F.map (τ.f r) = if lo ≤ r ∧ r ≤ M then 𝟙 _ else 0 := fun r ↦ by
    by_cases h : lo ≤ r ∧ r ≤ M
    · rw [degTrunc_f_of_mem hd' h, if_pos h, CategoryTheory.Functor.map_id]
    · rw [degTrunc_f_of_not_mem hd' h, if_neg h, Functor.map_zero]
  have hfg : (e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem) ≫ LiftComplex.karTruncTo P.p P.p_idem ≫ e.inv =
      F.projF.mapH τ := by
    ext r
    simp only [comp_f, karTruncFrom_f, karTruncTo_f, LTheory.InvFunctor.mapH,
      Functor.mapHomologicalComplex_map_f, hτ]
    split_ifs with h
    · rw [hp r h.1 h.2]; erw [comp_id, id_comp]; exact iso_hom_inv_f e r
    · rw [hp0 r h]; erw [zero_comp, comp_zero]; rfl
  have hgf : (LiftComplex.karTruncTo P.p P.p_idem ≫ e.inv) ≫ e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem = P.p := by
    ext r; simp
  have hpf : F.projF.mapH τ ≫ e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem =
      e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem := by
    ext r
    simp only [comp_f, karTruncFrom_f, LTheory.InvFunctor.mapH, Functor.mapHomologicalComplex_map_f, hτ]
    split_ifs with h
    · erw [id_comp]
    · rw [hp0 r h]; erw [zero_comp, comp_zero]
  have hgp : P.p ≫ LiftComplex.karTruncTo P.p P.p_idem ≫ e.inv = LiftComplex.karTruncTo P.p P.p_idem ≫ e.inv := by
    ext r; simp [reassoc_of% f_idem P.p P.p_idem]
  have hconj' : Compression.dualHom F.quot.inv M (e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem) ≫
      F.projF.mapDual φ'' ≫ e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem = P.φ := by
    rw [dualHom_comp]
    simp only [assoc]
    rw [reassoc_of% hconj, karTruncTo_comp_from, ← assoc (Compression.dualHom _ M (LiftComplex.karTruncFrom P.p P.p_idem)),
      ← dualHom_comp, karTruncTo_comp_from, P.φ_kar]
  let L : F.QuotPoincare M :=
    { C := C''
      p := τ
      p_idem := degTrunc_idem hd'
      support := (supportedIn_degTrunc hd').mono hlo le_rfl
      φ := φ''
      φ_kar := hkar
      symm := hsym
      poincare := isPoincare_of_strict P (F.projF.mapDual_kar hkar) _ _ hfg hgf hpf hconj' }
  exact ⟨L, supportedIn_degTrunc hd', fun r h h' ↦ degTrunc_f_of_mem hd' ⟨h, h'⟩,
    ⟨LiftComplex.strictIsometry (Q := L.toQuot) _ _ hfg hgf hpf hgp hconj'⟩⟩

end KaroubiFiltration

namespace SymPair

section TransportBdRel

variable {V : Type*} [Category V] [Preadditive V] [Linear ℚ V] [HasFiniteBiproducts V]
  [HasBinaryBiproducts V] {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.SymPair J N)
  {C' : ChainComplex V ℤ} {p' : C' ⟶ C'} (e : LTheory.KarHtpyEquiv X.bd.p p')

private abbrev transportBdCone : LTheory.cone (e.g ≫ X.j) ⟶ LTheory.cone X.j :=
  LTheory.coneMap e.g X.pD (by simp : e.g ≫ X.j = (e.g ≫ X.j) ≫ X.pD)

private def transportBdRelHomotopy (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) :
    Homotopy (Compression.dualHom J (N + 1) (X.transportBdCone e) ≫ (X.transportBd e hp' hs).Ψ) X.Ψ := by
  have hl (r r' : ℤ) : (Compression.dualHom J N X.pD).f r ≫ (X.transportBdδφ e).hom r r' =
      (X.transportBdδφ e).hom r r' := by
    conv_lhs => rw [← X.transportBdδφ_kar e]
    rw [← assoc, ← comp_f, ← dualHom_comp, X.pD_idem, X.transportBdδφ_kar]
  have hid : Compression.dualHom J (N + 1) (X.transportBdCone e) ≫ LTheory.relDuality (X.transportBdδφ e) =
      LTheory.relDuality (X.transportBdδφ₀ e) := by
    ext r
    simp [star_coneMap_f (by simp : e.g ≫ X.j = (e.g ≫ X.j) ≫ X.pD) _ _ (down_rel_sub N r),
      star_comp_relTop _ hl]
    rfl
  exact (Homotopy.ofEq hid).trans
    (LTheory.transportRelDualityHomotopy (X.bdW e) (X.transportBdδφ₀ e) X.δφ fun _ _ ↦ rfl)

end TransportBdRel

@[simp]
lemma inr_comp_transportBdCone {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.SymPair J N) {C' : ChainComplex V ℤ} {p' : C' ⟶ C'}
    (e : LTheory.KarHtpyEquiv X.bd.p p') : inr (e.g ≫ X.j) ≫ X.transportBdCone e = X.pD ≫ inr X.j := by
  ext i; simp

end SymPair

namespace InvFunctor

variable {V W : Type*} [Category V] [Preadditive V] [Category W] [Preadditive W]
  {J : Compression.StrictInvolution V} {J' : Compression.StrictInvolution W} (Φ : LTheory.InvFunctor J J') {N : ℤ}

lemma mapDual_dualHom_comp {C C' D : ChainComplex V ℤ} (g : C ⟶ C')
    (ψ : Compression.dualComplex J N C ⟶ D) :
    Φ.mapDual (Compression.dualHom J N g ≫ ψ) = Compression.dualHom J' N (Φ.mapH g) ≫ Φ.mapDual ψ := by
  ext r; simp [Φ.map_star]; rfl

lemma mapDual_comp {C D D' : ChainComplex V ℤ} (ψ : Compression.dualComplex J N C ⟶ D) (g : D ⟶ D') :
    Φ.mapDual (ψ ≫ g) = Φ.mapDual ψ ≫ Φ.mapH g := by
  ext r; simp; rfl

lemma mapDual_units_smul {C D : ChainComplex V ℤ} (u : ℤˣ) (ψ : Compression.dualComplex J N C ⟶ D) :
    Φ.mapDual (u • ψ) = u • Φ.mapDual ψ := by
  ext r; simp; rfl

lemma mapDual_neg {C D : ChainComplex V ℤ} (ψ : Compression.dualComplex J N C ⟶ D) :
    Φ.mapDual (-ψ) = -Φ.mapDual ψ := by
  ext r; simp; rfl

private def mapDualHomotopy {C D : ChainComplex V ℤ} {ψ ψ' : Compression.dualComplex J N C ⟶ D}
    (H : Homotopy ψ ψ') : Homotopy (Φ.mapDual ψ) (Φ.mapDual ψ') :=
  LTheory.homotopyCongr ((Φ.F.mapHomotopy H).compLeft (Φ.mapDualIso N C).inv) (Φ.mapDual_eq ψ).symm
    (Φ.mapDual_eq ψ').symm

end InvFunctor

namespace SymPair

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

lemma mapDual_Ψ_eq (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    F.projF.mapDual X.Ψ =
      Compression.dualHom F.quot.inv (N + 1) (F.projF.mapH (inr X.j)) ≫ (X.toQuot F hU).φ := by
  have hZ : ∀ r, IsZero ((X.map F.projF).bd.C.X r) := fun r ↦ F.isZero_proj_obj (hU r)
  rw [← F.projF.dualHom_coneComparison_comp_relDuality X.δφ]
  have h2 := (X.map F.projF).relDuality_eq_of_isZero hZ
  erw [show LTheory.relDuality (F.projF.mapRel X.δφ) = LTheory.relDuality (X.map F.projF).δφ from rfl, h2,
    ← assoc, ← dualHom_comp]
  congr 2
  ext i; simp
  exact F.projF.inrX_coneComparison_f X.j i

end SymPair

lemma SymPoincare.HomotopyIsometry.nonempty_of_conj {V : Type*} [Category V] [Preadditive V]
    {J : Compression.StrictInvolution V} {M : ℤ} {P Q : LTheory.SymPoincare J M} (f : P.C ⟶ Q.C)
    (hf : P.p ≫ f ≫ Q.p = f) (he : LTheory.IsKarEquiv P.p Q.p f)
    (H : Homotopy (Compression.dualHom J M f ≫ P.φ ≫ f) Q.φ) :
    Nonempty (LTheory.SymPoincare.HomotopyIsometry P Q) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := he
  exact ⟨⟨f, g, hf, hg, H₂, H₁, H⟩⟩

namespace SymComplex

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.SymComplex J (N + 1))

@[simp]
lemma inr_comp_coneπ : inr X.bdJ ≫ X.coneπ = -X.φ := by
  ext s; simp

end SymComplex

protected def SymPoincare.HomotopyIsometry.ofEq' {V : Type*} [Category V] [Preadditive V]
    {J : Compression.StrictInvolution V} {M : ℤ} {P Q : LTheory.SymPoincare J M} (h : P = Q) :
    LTheory.SymPoincare.HomotopyIsometry P Q :=
  h ▸ .refl P

namespace SymComplex

@[simp]
lemma bdJ_comp_dualHom_p {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.SymComplex J (N + 1)) :
    X.bdJ ≫ Compression.dualHom J (N + 1) X.p = X.bdJ := by
  conv_lhs => rw [← X.bdJ_kar]
  rw [assoc, assoc, X.dualHom_p_idem, X.bdJ_kar]

section BdTransport

variable {V : Type*} [Category V] [Preadditive V] [Linear ℚ V] [HasFiniteBiproducts V]
  [HasBinaryBiproducts V] {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.SymComplex J (N + 1))
  {C' : ChainComplex V ℤ} {p' : C' ⟶ C'} (e : LTheory.KarHtpyEquiv X.bdP p')

private def bdTW₀ : Homotopy (Compression.dualHom J N (e.f ≫ e.g) ≫ X.bdφ ≫ e.f ≫ e.g) X.bdφ :=
  LTheory.karHomotopy (p := Compression.dualHom J N X.bdP) (q := X.bdP)
    (LTheory.homotopyCongr (LTheory.conjHomotopy e.fg (Homotopy.refl X.bdφ)) rfl X.bdφ_kar)
    (by simp only [assoc, e.gp]; rw [← assoc (Compression.dualHom J N X.bdP), ← dualHom_comp, assoc, e.gp])
    X.bdφ_kar

omit [Linear ℚ V] [HasFiniteBiproducts V] in
lemma bdTW₀_kar (r r' : ℤ) : (Compression.dualHom J N X.bdP).f r ≫ (X.bdTW₀ e).hom r r' ≫ X.bdP.f r' =
    (X.bdTW₀ e).hom r r' := by
  have h₁ : X.bdP.f r' ≫ X.bdP.f r' = X.bdP.f r' := idem_f X.bdP_idem r'
  have h₂ : (Compression.dualHom J N X.bdP).f r ≫ (Compression.dualHom J N X.bdP).f r = (Compression.dualHom J N X.bdP).f r :=
    idem_f (dualHom_idem X.bdP_idem) r
  have e₀ : (X.bdTW₀ e).hom r r' = (Compression.dualHom J N X.bdP).f r ≫
      (LTheory.conjHomotopy e.fg (Homotopy.refl X.bdφ)).hom r r' ≫ X.bdP.f r' := rfl
  rw [e₀, assoc, assoc, h₁, ← assoc, h₂]

private def bdTW : Homotopy (Compression.dualHom J N (e.f ≫ e.g) ≫ X.bdφ ≫ e.f ≫ e.g) X.bdφ :=
  LTheory.symmHomotopy (X.bdφ_symm.conj _) X.bdφ_symm (X.bdTW₀ e)

omit [HasFiniteBiproducts V] in
lemma bdTW_kar (r r' : ℤ) : (Compression.dualHom J N X.bdP).f r ≫ (X.bdTW e).hom r r' ≫ X.bdP.f r' =
    (X.bdTW e).hom r r' :=
  kar_symmHomotopy_hom X.bdP_idem _ _ _ (X.bdTW₀_kar e) r r'

private def bdTδφ₀ :
    Homotopy (Compression.dualHom J N X.bdJ ≫ (Compression.dualHom J N (e.f ≫ e.g) ≫ X.bdφ ≫ e.f ≫ e.g) ≫ X.bdJ) 0 :=
  (((X.bdTW e).compRight X.bdJ).compLeft (Compression.dualHom J N X.bdJ)).trans X.bdRel

private def bdTδφ : Homotopy (Compression.dualHom J N (e.g ≫ X.bdJ) ≫ (Compression.dualHom J N e.f ≫ X.bdφ ≫ e.f) ≫
    e.g ≫ X.bdJ) 0 :=
  LTheory.homotopyCongr (X.bdTδφ₀ e) (by simp) rfl

omit [HasFiniteBiproducts V] in
lemma bdTδφ_hom : (X.bdTδφ e).hom =
    (fun r r' ↦ (Compression.dualHom J N X.bdJ).f r ≫ (X.bdTW e).hom r r' ≫ X.bdJ.f r') + X.bdRel.hom :=
  rfl

omit [HasFiniteBiproducts V] in
lemma bdTδφ_kar (r r' : ℤ) : (Compression.dualHom J N (Compression.dualHom J (N + 1) X.p)).f r ≫ (X.bdTδφ e).hom r r' ≫
    (Compression.dualHom J (N + 1) X.p).f r' = (X.bdTδφ e).hom r r' := by
  have hj : X.bdJ ≫ Compression.dualHom J (N + 1) X.p = X.bdJ := X.bdJ_comp_dualHom_p
  have h₁ : (Compression.dualHom J N (Compression.dualHom J (N + 1) X.p)).f r ≫ (Compression.dualHom J N X.bdJ).f r =
      (Compression.dualHom J N X.bdJ).f r := by
    rw [← comp_f, ← dualHom_comp, hj]
  have h₂ : X.bdJ.f r' ≫ (Compression.dualHom J (N + 1) X.p).f r' = X.bdJ.f r' := by rw [← comp_f, hj]
  simp only [bdTδφ_hom, Pi.add_apply, comp_add, add_comp, assoc, h₂, reassoc_of% h₁]
  simp [SymComplex.bdRel, Homotopy.ofEq]

omit [HasFiniteBiproducts V] in
lemma isSymmHomotopy_bdTδφ : LTheory.IsSymmHomotopy J N (X.bdTδφ e) := by
  have hR : LTheory.transposeHomFamily J N X.bdRel.hom = X.bdRel.hom := by
    funext r r'; simp [SymComplex.bdRel, Homotopy.ofEq, LTheory.transposeHomFamily]
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom, bdTδφ_hom, transposeHomFamily_add,
    transposeHomFamily_conj', transposeHomFamily_eq (show LTheory.IsSymmHomotopy J N (X.bdTW e) from
      isSymmHomotopy_symmHomotopy _ _ _), hR]

private abbrev bdTCone : LTheory.cone (e.g ≫ X.bdJ) ⟶ LTheory.cone X.bdJ :=
  LTheory.coneMap e.g (Compression.dualHom J (N + 1) X.p)
    (by rw [assoc, ← X.bdP_comp_bdJ, e.gp_assoc] : e.g ≫ X.bdJ = (e.g ≫ X.bdJ) ≫ _)

omit [Linear ℚ V] [HasFiniteBiproducts V] in
@[simp]
lemma inr_comp_bdTCone : inr (e.g ≫ X.bdJ) ≫ X.bdTCone e = Compression.dualHom J (N + 1) X.p ≫ inr X.bdJ := by
  ext i; simp

omit [HasFiniteBiproducts V] in
lemma relDuality_bdTδφ_eq :
    Compression.dualHom J (N + 1) (X.bdTCone e) ≫ LTheory.relDuality (X.bdTδφ e) = LTheory.relDuality (X.bdTδφ₀ e) := by
  have hl (r r' : ℤ) : (Compression.dualHom J N (Compression.dualHom J (N + 1) X.p)).f r ≫ (X.bdTδφ e).hom r r' =
      (X.bdTδφ e).hom r r' := by
    conv_lhs => rw [← X.bdTδφ_kar e]
    rw [← assoc, ← comp_f, ← dualHom_comp, X.dualHom_p_idem, X.bdTδφ_kar]
  have hT (r : ℤ) : X.p.f (N + 1 - (N + 1 - r)) ≫ LTheory.relTop (X.bdTδφ e) r = LTheory.relTop (X.bdTδφ e) r := by
    simpa using star_comp_relTop (X.bdTδφ e) hl r
  ext r
  simp [star_coneMap_f (by rw [assoc, ← X.bdP_comp_bdJ, e.gp_assoc] :
      e.g ≫ X.bdJ = (e.g ≫ X.bdJ) ≫ Compression.dualHom J (N + 1) X.p) _ _ (down_rel_sub N r), hT]
  rfl

private def bdTRelHomotopy :
    Homotopy (Compression.dualHom J (N + 1) (X.bdTCone e) ≫ LTheory.relDuality (X.bdTδφ e)) (LTheory.relDuality X.bdRel) :=
  (Homotopy.ofEq (X.relDuality_bdTδφ_eq e)).trans
    (LTheory.transportRelDualityHomotopy (X.bdTW e) (X.bdTδφ₀ e) X.bdRel fun _ _ ↦ rfl)

lemma isKarEquiv_bdT (hp' : p' ≫ p' = p') :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap p' (Compression.dualHom J (N + 1) X.p)
      (comm_of_kar hp' X.dualHom_p_idem (by simp :
        p' ≫ (e.g ≫ X.bdJ) ≫ Compression.dualHom J (N + 1) X.p = e.g ≫ X.bdJ))))
      (Compression.dualHom J (N + 1) X.p) (LTheory.relDuality (X.bdTδφ e)) := by
  have hj : p' ≫ (e.g ≫ X.bdJ) ≫ Compression.dualHom J (N + 1) X.p = e.g ≫ X.bdJ := by simp
  have hc : e.g ≫ X.bdJ = (e.g ≫ X.bdJ) ≫ Compression.dualHom J (N + 1) X.p := by simp
  have hC := isKarEquiv_coneMap hp' X.dualHom_p_idem X.bdP_idem X.dualHom_p_idem hj X.bdJ_kar
    e.g_kar (by simp) hc e.symm.isKarEquiv (LTheory.KarHtpyEquiv.refl X.dualHom_p_idem).isKarEquiv
  have hl (r r' : ℤ) : (Compression.dualHom J N (Compression.dualHom J (N + 1) X.p)).f r ≫ (X.bdTδφ e).hom r r' =
      (X.bdTδφ e).hom r r' := by
    conv_lhs => rw [← X.bdTδφ_kar e]
    rw [← assoc, ← comp_f, ← dualHom_comp, X.dualHom_p_idem, X.bdTδφ_kar]
  have hr (r r' : ℤ) : (X.bdTδφ e).hom r r' ≫ (Compression.dualHom J (N + 1) X.p).f r' =
      (X.bdTδφ e).hom r r' := by
    conv_lhs => rw [← X.bdTδφ_kar e]
    rw [assoc, assoc, ← comp_f, X.dualHom_p_idem, X.bdTδφ_kar]
  have hΨ := X.isKarEquiv_relDuality.of_homotopy (LTheory.homotopyCongr (LTheory.transportRelDualityHomotopy
    (X.bdTW e) (X.bdTδφ₀ e) X.bdRel fun _ _ ↦ rfl).symm rfl (X.relDuality_bdTδφ_eq e).symm)
  refine LTheory.IsKarEquiv.of_comp_left hC.dualHom (dualHom_kar ?_) hΨ ?_
    (dualHom_idem (coneMap_idem _ X.bdP_idem X.dualHom_p_idem))
    (dualHom_idem (coneMap_idem _ hp' X.dualHom_p_idem)) X.dualHom_p_idem
  · rw [coneMap_comp, coneMap_comp]; congr 1 <;> simp
  · have hφ' : Compression.dualHom J N p' ≫ (Compression.dualHom J N e.f ≫ X.bdφ ≫ e.f) =
        Compression.dualHom J N e.f ≫ X.bdφ ≫ e.f := by rw [← assoc, ← dualHom_comp, e.fp]
    rw [← assoc, dualHom_coneMap_comp_relDuality _ _ hφ' hl, relDuality_comp_pD (by simp) _ hr]

private abbrev bdTBd (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) : LTheory.SymPoincare J N where
  C := C'
  p := p'
  p_idem := hp'
  support := hs
  φ := Compression.dualHom J N e.f ≫ X.bdφ ≫ e.f
  φ_kar := by simp only [assoc, e.fp]; rw [← assoc, ← dualHom_comp, e.fp]
  symm := X.bdφ_symm.conj e.f
  poincare := (e.dual J N).isKarEquiv.comp (LTheory.IsKarEquiv.comp X.bdφ_poincare e.isKarEquiv
    (dualHom_idem X.bdP_idem) X.bdP_idem hp') (dualHom_idem hp') (dualHom_idem X.bdP_idem) hp'

@[simp] lemma bdTBd_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTBd.{_lu0, _lu1} X e hp' hs)) C' := by intros; rfl
@[simp] lemma bdTBd_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTBd.{_lu0, _lu1} X e hp' hs)) p' := by intros; rfl
@[simp] lemma bdTBd_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTBd.{_lu0, _lu1} X e hp' hs)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.SymComplex.bdφ.{_lu1, _lu0} X) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e))) := by intros; rfl
private abbrev bdTransport (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) (hX : LTheory.SupportedIn X.p 0 (N + 1)) :
    LTheory.SymPair J N where
  bd := X.bdTBd e hp' hs
  D := Compression.dualComplex J (N + 1) X.C
  pD := Compression.dualHom J (N + 1) X.p
  pD_idem := X.dualHom_p_idem
  support := (hX.dualHom (J := J) (N := N + 1)).mono (by omega) (by omega)
  j := e.g ≫ X.bdJ
  j_kar := by simp
  δφ := X.bdTδφ e
  δφ_kar := X.bdTδφ_kar e
  symm := X.isSymmHomotopy_bdTδφ e
  poincare := X.isKarEquiv_bdT e hp'

@[simp] lemma bdTransport_D_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N) (hX : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPair.D.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTransport.{_lu0, _lu1} X e hp' hs hX)) r) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymComplex.C.{_lu1, _lu0} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)) := by intros; rfl
@[simp] lemma bdTransport_D_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N) (hX : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (r r' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.SymPair.D.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTransport.{_lu0, _lu1} X e hp' hs hX)) r r') (HSMul.hSMul.{0, _lu1, _lu1} r.negOnePow (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.SymComplex.C.{_lu1, _lu0} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r') (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)))) := by intros; rfl
@[simp] lemma bdTransport_bd.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N) (hX : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{max (_lu0 + 1) (_lu1 + 1)} (HSFormal.LTheory.SymPair.bd.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTransport.{_lu0, _lu1} X e hp' hs hX)) (HSFormal.LTheory.SymComplex.bdTBd.{_lu0, _lu1} X e hp' hs) := by intros; rfl
@[simp] lemma bdTransport_j.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N) (hX : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.j.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTransport.{_lu0, _lu1} X e hp' hs hX)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu1, _lu0} e) (HSFormal.LTheory.SymComplex.bdJ.{_lu1, _lu0} X)) := by intros; rfl
@[simp] lemma bdTransport_pD.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N) (hX : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.pD.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTransport.{_lu0, _lu1} X e hp' hs hX)) (HSFormal.Compression.dualHom.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X)) := by intros; rfl
@[simp] lemma bdTransport_δφ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N) (hX : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.bdTransport.{_lu0, _lu1} X e hp' hs hX)) (HSFormal.LTheory.SymComplex.bdTδφ.{_lu0, _lu1} X e) := by intros; rfl
end BdTransport

section Trunc

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.SymComplex J (N + 1))

private abbrev coneP : LTheory.cone X.φ ⟶ LTheory.cone X.φ := LTheory.coneMap (Compression.dualHom J (N + 1) X.p) X.p X.comm

lemma coneP_idem : X.coneP ≫ X.coneP = X.coneP := coneMap_idem _ X.dualHom_p_idem X.p_idem

lemma bdP_eq : X.bdP = LTheory.desuspMap X.coneP := rfl

variable (a : X.C.X 0 ⟶ (Compression.dualComplex J (N + 1) X.C).X 0) (b : X.C.X 0 ⟶ X.C.X 1)

protected def botS : (LTheory.cone X.φ).X 0 ⟶ (LTheory.cone X.φ).X 1 :=
  X.coneP.f 0 ≫ sndX X.φ 0 ≫ (a ≫ inlX X.φ 0 1 (by simp) + b ≫ inrX X.φ 1) ≫ X.coneP.f 1

lemma coneP_f_eq_zero (hX : LTheory.SupportedIn X.p 0 (N + 1)) {k : ℤ} (hk : k < 0) :
    X.coneP.f k = 0 := by
  rw [coneMap_f _ k (k - 1) (by simp)]
  simp [hX k (by omega), hX (N + 1 - (k - 1)) (by omega)]

lemma botS_kar : X.coneP.f 0 ≫ X.botS a b ≫ X.coneP.f 1 = X.botS a b := by
  simp only [SymComplex.botS, ← assoc, ← comp_f, X.coneP_idem]
  simp only [assoc, ← comp_f, X.coneP_idem]

lemma botS_d (hX : LTheory.SupportedIn X.p 0 (N + 1))
    (hab : X.p.f 0 ≫ (a ≫ X.φ.f 0 + b ≫ X.C.d 1 0) ≫ X.p.f 0 = X.p.f 0) :
    X.botS a b ≫ (LTheory.cone X.φ).d 1 0 = X.coneP.f 0 := by
  have h1 : X.coneP.f 1 ≫ (LTheory.cone X.φ).d 1 0 = (LTheory.cone X.φ).d 1 0 ≫ X.coneP.f 0 := X.coneP.comm 1 0
  have hinl : inlX X.φ (-1) 0 (by simp) ≫ X.coneP.f 0 = 0 := by
    rw [inlX_coneMap_f _ 0 (-1) (by simp)]
    simp [hX (N + 1 - (-1)) (by omega)]
  have hd : (a ≫ inlX X.φ 0 1 (by simp) + b ≫ inrX X.φ 1) ≫ (LTheory.cone X.φ).d 1 0 ≫ X.coneP.f 0 =
      (a ≫ X.φ.f 0 + b ≫ X.C.d 1 0) ≫ X.p.f 0 ≫ inrX X.φ 0 := by
    rw [homotopyCofiber_d, add_comp, assoc, assoc, inlX_d_assoc X.φ 1 0 (-1) (by simp) (by simp),
      inrX_d_assoc]
    simp [hinl]
  rw [SymComplex.botS, assoc, assoc, assoc, h1, hd, ← assoc (X.coneP.f 0), coneMap_f_sndX,
    assoc, reassoc_of% hab, coneMap_f _ 0 (-1) (by simp)]
  simp [hX (N + 1 - (-1)) (by omega)]

private def botFam (i j : ℤ) (_ : (ComplexShape.down ℤ).Rel j i) : (LTheory.cone X.φ).X i ⟶ (LTheory.cone X.φ).X j :=
  if h : i = 0 then ((LTheory.cone X.φ).XIsoOfEq h).hom ≫ (-X.botS a b) ≫
    ((LTheory.cone X.φ).XIsoOfEq (by simp at *; omega : (1 : ℤ) = j)).hom else 0

lemma botFam_zero : X.botFam a b 0 1 (by simp) = -X.botS a b := by
  simp [botFam]

lemma botFam_ne {i j : ℤ} (h : (ComplexShape.down ℤ).Rel j i) (hi : i ≠ 0) :
    X.botFam a b i j h = 0 := by
  simp [botFam, hi]

private abbrev botX : LTheory.cone X.φ ⟶ LTheory.cone X.φ := Homotopy.nullHomotopicMap' (X.botFam a b) + X.coneP

private def botHomotopy : Homotopy (X.botX a b) X.coneP :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy' (X.botFam a b)).add (Homotopy.refl X.coneP)) rfl
    (zero_add _)

lemma botX_f_zero (hX : LTheory.SupportedIn X.p 0 (N + 1))
    (hab : X.p.f 0 ≫ (a ≫ X.φ.f 0 + b ≫ X.C.d 1 0) ≫ X.p.f 0 = X.p.f 0) :
    (X.botX a b).f 0 = 0 := by
  rw [botX, add_f_apply, Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℤ).Rel 1 0 by simp)
    (show (ComplexShape.down ℤ).Rel 0 (-1) by simp), X.botFam_ne a b _ (by omega : (-1 : ℤ) ≠ 0),
    botFam_zero, comp_zero, zero_add, neg_comp, X.botS_d a b hX hab, neg_add_cancel]

lemma botX_f_neg (hX : LTheory.SupportedIn X.p 0 (N + 1)) {k : ℤ} (hk : k < 0) : (X.botX a b).f k = 0 := by
  rw [botX, add_f_apply, Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℤ).Rel (k + 1) k by
    simp) (show (ComplexShape.down ℤ).Rel k (k - 1) by simp), X.botFam_ne a b _ (by omega),
    X.botFam_ne a b _ (by omega), X.coneP_f_eq_zero hX hk]
  simp

lemma botHomotopy_hom (i j : ℤ) : (X.botHomotopy a b).hom i j =
    if h : i + 1 = j then X.botFam a b i j h else 0 := by
  by_cases h : i + 1 = j <;> simp [botHomotopy, Homotopy.nullHomotopy'_hom, h]

lemma botHomotopy_kar (i j : ℤ) :
    X.coneP.f i ≫ (X.botHomotopy a b).hom i j ≫ X.coneP.f j = (X.botHomotopy a b).hom i j := by
  rw [botHomotopy_hom]
  split_ifs with h
  · by_cases hi : i = 0
    · subst hi
      obtain rfl : j = 1 := by simp at h; omega
      rw [botFam_zero]
      simp only [comp_neg, neg_comp, X.botS_kar]
    · rw [X.botFam_ne a b h hi]; simp
  · simp

theorem exists_truncLo (hX : LTheory.SupportedIn X.p 0 (N + 1))
    (hab : X.p.f 0 ≫ (a ≫ X.φ.f 0 + b ≫ X.C.d 1 0) ≫ X.p.f 0 = X.p.f 0) :
    ∃ q : X.bdC ⟶ X.bdC, q ≫ q = q ∧ LTheory.SupportedIn q 0 (N + 1) ∧ Nonempty (LTheory.KarHtpyEquiv X.bdP q) := by
  let H : Homotopy (LTheory.desuspMap (X.botX a b)) X.bdP := LTheory.desuspHomotopy (X.botHomotopy a b)
  have hH : ∀ i j, X.bdP.f i ≫ H.hom i j ≫ X.bdP.f j = H.hom i j := fun i j ↦ by
    show X.coneP.f (i + 1) ≫ (-(X.botHomotopy a b).hom (i + 1) (j + 1)) ≫ X.coneP.f (j + 1) =
      -(X.botHomotopy a b).hom (i + 1) (j + 1)
    rw [neg_comp, comp_neg, X.botHomotopy_kar]
  have hx : ∀ r, r < 0 → (LTheory.desuspMap (X.botX a b)).f r = 0 := fun r hr ↦ by
    show (X.botX a b).f (r + 1) = 0
    rcases lt_or_eq_of_le (show r + 1 ≤ 0 by omega) with h | h
    · exact X.botX_f_neg a b hX h
    · rw [h]; exact X.botX_f_zero a b hX hab
  refine ⟨LTheory.truncLo H 0, truncLo_idem X.bdP_idem hH hx, fun r hr ↦ ?_,
    ⟨LTheory.truncLoEquiv X.bdP_idem hH hx⟩⟩
  rcases hr with hr | hr
  · exact truncLo_f_below H (hx r hr) hr
  · rw [← truncLo_comp_p X.bdP_idem hH hx, comp_f]
    have : X.bdP.f r = 0 := by
      show X.coneP.f (r + 1) = 0
      rw [coneMap_f _ (r + 1) r (by simp)]
      simp [hX (r + 1) (by omega), hX (N + 1 - r) (by omega)]
    rw [this, comp_zero]

theorem exists_truncHi {q₁ : X.bdC ⟶ X.bdC} (e₁ : LTheory.KarHtpyEquiv X.bdP q₁) (hq₁ : q₁ ≫ q₁ = q₁)
    (hs₁ : LTheory.SupportedIn q₁ 0 (N + 1)) :
    ∃ q : X.bdC ⟶ X.bdC, q ≫ q = q ∧ LTheory.SupportedIn q 0 N ∧ Nonempty (LTheory.KarHtpyEquiv X.bdP q) := by
  let φ₁ := Compression.dualHom J N e₁.f ≫ X.bdφ ≫ e₁.f
  have hP : LTheory.IsKarEquiv (Compression.dualHom J N q₁) q₁ φ₁ :=
    (e₁.dual J N).isKarEquiv.comp (LTheory.IsKarEquiv.comp X.bdφ_poincare e₁.isKarEquiv
      (dualHom_idem X.bdP_idem) X.bdP_idem hq₁) (dualHom_idem hq₁) (dualHom_idem X.bdP_idem) hq₁
  have hk : Compression.dualHom J N q₁ ≫ φ₁ ≫ q₁ = φ₁ := by
    simp only [φ₁, assoc, e₁.fp]; rw [← assoc, ← dualHom_comp, e₁.fp]
  let ed := LTheory.KarHtpyEquiv.ofIsKarEquiv hP hk (dualHom_idem hq₁) hq₁
  have hsd : LTheory.SupportedIn (Compression.dualHom J N q₁) (-1) N := (hs₁.dualHom (J := J) (N := N)).mono
    (by omega) (by omega)
  refine ⟨ed.truncIdem hq₁ (-1) N hsd, ed.truncIdem_idem hq₁ (-1) N hsd, fun r hr ↦ ?_,
    ⟨e₁.trans (ed.symm.trans (ed.trunc hq₁ (-1) N hsd))⟩⟩
  rcases hr with hr | hr
  · rw [← ed.p_comp_truncIdem hq₁ (-1) N hsd, comp_f, hs₁ r (Or.inl hr), zero_comp]
  · exact ed.supportedIn_truncIdem hq₁ (-1) N hsd r (Or.inr hr)

theorem exists_trunc (hX : LTheory.SupportedIn X.p 0 (N + 1))
    (hab : X.p.f 0 ≫ (a ≫ X.φ.f 0 + b ≫ X.C.d 1 0) ≫ X.p.f 0 = X.p.f 0) :
    ∃ q : X.bdC ⟶ X.bdC, q ≫ q = q ∧ LTheory.SupportedIn q 0 N ∧ Nonempty (LTheory.KarHtpyEquiv X.bdP q) := by
  obtain ⟨q₁, hq₁, hs₁, ⟨e₁⟩⟩ := X.exists_truncLo a b hX hab
  exact X.exists_truncHi e₁ hq₁ hs₁

end Trunc

end SymComplex

namespace KaroubiFiltration.QuotPoincare

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M)
  (ε : L.C.X 0 ⟶ L.C.X 0)

private def epsF (r : ℤ) : L.C.X r ⟶ L.C.X r :=
  if h : r = 0 then (L.C.XIsoOfEq h).hom ≫ ε ≫ (L.C.XIsoOfEq h.symm).hom else 0

@[simp] lemma epsF_zero : L.epsF ε 0 = ε := by simp [epsF]

lemma epsF_ne {r : ℤ} (h : r ≠ 0) : L.epsF ε r = 0 := by simp [epsF, h]

private def qF (r : ℤ) : L.C.X r ⟶ L.C.X r := L.p.f r - L.epsF ε r

lemma qF_ne {r : ℤ} (h : r ≠ 0) : L.qF ε r = L.p.f r := by simp [qF, L.epsF_ne ε h]

lemma qF_zero : L.qF ε 0 = L.p.f 0 - ε := by simp [qF]

variable {L ε} (hp0 : L.p.f 0 = 𝟙 _) (hε : ε ≫ ε = ε)

omit hp0 in
include L in
lemma qF_neg_one : L.qF ε (-1) = 0 := by
  rw [L.qF_ne ε (by omega), L.support (-1) (by omega)]

include hp0 in
lemma p_qF (r : ℤ) : L.p.f r ≫ L.qF ε r = L.qF ε r := by
  by_cases h : r = 0
  · subst h; rw [hp0, id_comp]
  · rw [L.qF_ne ε h, f_idem L.p L.p_idem]

include hp0 in
lemma qF_p (r : ℤ) : L.qF ε r ≫ L.p.f r = L.qF ε r := by
  by_cases h : r = 0
  · subst h; rw [hp0, comp_id]
  · rw [L.qF_ne ε h, f_idem L.p L.p_idem]

include hp0 in
lemma d_neg_one : L.C.d 0 (-1) = 0 := by
  rw [← id_comp (L.C.d 0 (-1)), ← hp0, L.p.comm, L.support (-1) (by omega), comp_zero]

include hp0 hε in
lemma qF_idem (r : ℤ) : L.qF ε r ≫ L.qF ε r = L.qF ε r := by
  by_cases h : r = 0
  · subst h; simp [qF_zero, hp0, hε]
  · rw [L.qF_ne ε h, f_idem L.p L.p_idem]

lemma map_qF (hU : LTheory.FactorsThrough F.U ε) (r : ℤ) :
    F.proj.F.map (L.qF ε r) = F.proj.F.map (L.p.f r) := by
  rw [F.proj_map_eq_iff, qF, sub_sub_cancel_left]
  by_cases h : r = 0
  · subst h; simpa using hU.neg
  · rw [L.epsF_ne ε h, neg_zero]; exact LTheory.FactorsThrough.zero

variable (L ε)

private abbrev flatC : ChainComplex A ℤ where
  X := L.C.X
  d i j := L.p.f i ≫ L.C.d i j ≫ L.qF ε j
  shape i j h := by simp [L.C.shape i j h]
  d_comp_d' i j k _ hjk := by
    by_cases h : j = 0
    · subst h
      obtain rfl : k = -1 := by simp at hjk; omega
      simp [qF_neg_one]
    · simp only [assoc, L.qF_ne ε h, f_idem_assoc L.p L.p_idem, L.p.comm_assoc j k,
        HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]

@[simp] lemma flatC_X : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M) (ε : L.C.X 0 ⟶ L.C.X 0) (a : ℤ), (L.flatC ε).X a = L.C.X a := by intros; rfl
@[simp] lemma flatC_d : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M) (ε : L.C.X 0 ⟶ L.C.X 0) (i j : ℤ), (L.flatC ε).d i j = CategoryTheory.CategoryStruct.comp (L.p.f i) (CategoryTheory.CategoryStruct.comp (L.C.d i j) (L.qF ε j)) := by intros; rfl
private def flatTo : L.C ⟶ L.flatC ε where
  f r := L.qF ε r
  comm' i j hij := by
    by_cases h : i = 0
    · subst h
      obtain rfl : j = -1 := by simp at hij; omega
      simp [qF_neg_one]
    · simp only [flatC_d]
      rw [L.qF_ne ε h, ← assoc, f_idem L.p L.p_idem, L.p.comm_assoc, p_qF hp0]

@[simp] lemma flatTo_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M) (ε : L.C.X 0 ⟶ L.C.X 0) (hp0 : L.p.f 0 = CategoryTheory.CategoryStruct.id (L.C.X 0)) (r : ℤ), (L.flatTo ε hp0).f r = L.qF ε r := by intros; rfl
private def flatP : L.flatC ε ⟶ L.flatC ε where
  f r := L.qF ε r
  comm' i j hij := by
    by_cases h : i = 0
    · subst h
      obtain rfl : j = -1 := by simp at hij; omega
      simp [qF_neg_one]
    · simp only [flatC_d]
      rw [L.qF_ne ε h, ← assoc, f_idem L.p L.p_idem, assoc, assoc, qF_idem hp0 hε]

@[simp] lemma flatP_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M) (ε : L.C.X 0 ⟶ L.C.X 0) (hp0 : L.p.f 0 = CategoryTheory.CategoryStruct.id (L.C.X 0)) (hε : CategoryTheory.CategoryStruct.comp ε ε = ε) (r : ℤ), (L.flatP ε hp0 hε).f r = L.qF ε r := by intros; rfl
lemma flatP_idem : L.flatP ε hp0 hε ≫ L.flatP ε hp0 hε = L.flatP ε hp0 hε := by
  ext r; exact qF_idem hp0 hε r

lemma flatTo_flatP : L.flatTo ε hp0 ≫ L.flatP ε hp0 hε = L.flatTo ε hp0 := by
  ext r; exact qF_idem hp0 hε r

lemma flatP_support (hM : 0 ≤ M) : LTheory.SupportedIn (L.flatP ε hp0 hε) 0 M := fun r hr ↦ by
  rw [flatP_f, L.qF_ne ε (by omega), L.support r hr]

private abbrev flatφ : Compression.dualComplex A.inv M (L.flatC ε) ⟶ L.flatC ε :=
  Compression.dualHom A.inv M (L.flatTo ε hp0) ≫ L.φ ≫ L.flatTo ε hp0

lemma flatφ_kar : Compression.dualHom A.inv M (L.flatP ε hp0 hε) ≫ L.flatφ ε hp0 ≫ L.flatP ε hp0 hε =
    L.flatφ ε hp0 := by
  simp only [flatφ, assoc, flatTo_flatP]
  rw [← assoc, ← dualHom_comp, flatTo_flatP]

lemma flatφ_f (r : ℤ) : (L.flatφ ε hp0).f r =
    A.inv.star (L.qF ε (M - r)) ≫ L.φ.f r ≫ L.qF ε r := rfl

variable (hU : LTheory.FactorsThrough F.U ε)

include hU in
lemma map_flatφ_f (r : ℤ) : F.proj.F.map ((L.flatφ ε hp0).f r) = F.proj.F.map (L.φ.f r) := by
  have hk : A.inv.star (L.p.f (M - r)) ≫ L.φ.f r ≫ L.p.f r = L.φ.f r := by
    simpa using congrArg (fun f ↦ f.f r) L.φ_kar
  rw [flatφ_f, Functor.map_comp, Functor.map_comp, F.proj.map_star, map_qF hU, map_qF hU,
    ← F.proj.map_star, ← Functor.map_comp, ← Functor.map_comp, hk]

private def flatFrom : F.projF.mapC (L.flatC ε) ⟶ F.projF.mapC L.C where
  f r := F.proj.F.map (L.qF ε r)
  comm' i j _ := by
    have h : L.p.f i ≫ L.C.d i j ≫ L.p.f j ≫ L.p.f j = L.p.f i ≫ L.C.d i j := by
      rw [f_idem L.p L.p_idem, ← L.p.comm, f_idem_assoc L.p L.p_idem]
    change F.proj.F.map (L.qF ε i) ≫ F.proj.F.map (L.C.d i j) =
      F.proj.F.map ((L.flatC ε).d i j) ≫ F.proj.F.map (L.qF ε j)
    simp only [flatC_d, Functor.map_comp, map_qF hU]
    simp only [← Functor.map_comp, assoc]
    rw [h]

@[simp] lemma flatFrom_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M) (ε : L.C.X 0 ⟶ L.C.X 0) (hU : HSFormal.LTheory.FactorsThrough F.U ε) (r : ℤ), (L.flatFrom ε hU).f r = F.proj.F.map (L.qF ε r) := by intros; rfl
lemma flat_fg : L.flatFrom ε hU ≫ F.projF.mapH (L.flatTo ε hp0) =
    F.projF.mapH (L.flatP ε hp0 hε) := by
  ext r
  change F.proj.F.map (L.qF ε r) ≫ F.proj.F.map (L.qF ε r) = F.proj.F.map (L.qF ε r)
  rw [← Functor.map_comp, qF_idem hp0 hε]

lemma flat_gf : F.projF.mapH (L.flatTo ε hp0) ≫ L.flatFrom ε hU = F.projF.mapH L.p := by
  ext r
  change F.proj.F.map (L.qF ε r) ≫ F.proj.F.map (L.qF ε r) = F.proj.F.map (L.p.f r)
  rw [map_qF hU, ← Functor.map_comp, f_idem L.p L.p_idem]

lemma flat_pf : F.projF.mapH (L.flatP ε hp0 hε) ≫ L.flatFrom ε hU = L.flatFrom ε hU := by
  ext r
  change F.proj.F.map (L.qF ε r) ≫ F.proj.F.map (L.qF ε r) = F.proj.F.map (L.qF ε r)
  rw [← Functor.map_comp, qF_idem hp0 hε]

lemma flat_gp : F.projF.mapH L.p ≫ F.projF.mapH (L.flatTo ε hp0) =
    F.projF.mapH (L.flatTo ε hp0) := by
  rw [← Functor.map_comp]; congr 1; ext r; exact p_qF hp0 r

lemma flat_conj : Compression.dualHom F.quot.inv M (L.flatFrom ε hU) ≫ F.projF.mapDual (L.flatφ ε hp0) ≫
    L.flatFrom ε hU = F.projF.mapDual L.φ := by
  have hk (r : ℤ) : A.inv.star (L.p.f (M - r)) ≫ L.φ.f r ≫ L.p.f r = L.φ.f r := by
    simpa using congrArg (fun f ↦ f.f r) L.φ_kar
  ext r
  have e₁ : (Compression.dualHom F.quot.inv M (L.flatFrom ε hU) ≫ F.projF.mapDual (L.flatφ ε hp0) ≫
      L.flatFrom ε hU).f r = F.quot.inv.star (F.proj.F.map (L.qF ε (M - r))) ≫
        F.proj.F.map ((L.flatφ ε hp0).f r) ≫ F.proj.F.map (L.qF ε r) := rfl
  rw [e₁, L.map_flatφ_f ε hp0 hU, map_qF hU, map_qF hU, ← F.proj.map_star, ← Functor.map_comp,
    ← Functor.map_comp, hk]
  rfl

protected def flat (hM : 0 ≤ M) : F.QuotPoincare M where
  C := L.flatC ε
  p := L.flatP ε hp0 hε
  p_idem := L.flatP_idem ε hp0 hε
  support := L.flatP_support ε hp0 hε hM
  φ := L.flatφ ε hp0
  φ_kar := L.flatφ_kar ε hp0 hε
  symm := L.symm.conj _
  poincare := isPoincare_of_strict L.toQuot (F.projF.mapDual_kar (L.flatφ_kar ε hp0 hε))
    (L.flatFrom ε hU) (F.projF.mapH (L.flatTo ε hp0)) (L.flat_fg ε hp0 hε hU)
    (L.flat_gf ε hp0 hU) (L.flat_pf ε hp0 hε hU) (L.flat_conj ε hp0 hU)

@[simp] lemma flat_C : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M) (ε : L.C.X 0 ⟶ L.C.X 0) (hp0 : L.p.f 0 = CategoryTheory.CategoryStruct.id (L.C.X 0)) (hε : CategoryTheory.CategoryStruct.comp ε ε = ε) (hU : HSFormal.LTheory.FactorsThrough F.U ε) (hM : 0 ≤ M), (L.flat ε hp0 hε hU hM).C = L.flatC ε := by intros; rfl
@[simp] lemma flat_p : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M) (ε : L.C.X 0 ⟶ L.C.X 0) (hp0 : L.p.f 0 = CategoryTheory.CategoryStruct.id (L.C.X 0)) (hε : CategoryTheory.CategoryStruct.comp ε ε = ε) (hU : HSFormal.LTheory.FactorsThrough F.U ε) (hM : 0 ≤ M), (L.flat ε hp0 hε hU hM).p = L.flatP ε hp0 hε := by intros; rfl
@[simp] lemma flat_φ : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {M : ℤ} (L : F.QuotPoincare M) (ε : L.C.X 0 ⟶ L.C.X 0) (hp0 : L.p.f 0 = CategoryTheory.CategoryStruct.id (L.C.X 0)) (hε : CategoryTheory.CategoryStruct.comp ε ε = ε) (hU : HSFormal.LTheory.FactorsThrough F.U ε) (hM : 0 ≤ M), (L.flat ε hp0 hε hU hM).φ = L.flatφ ε hp0 := by intros; rfl
private def flatIso (hM : 0 ≤ M) :
    LTheory.SymPoincare.HomotopyIsometry (L.flat ε hp0 hε hU hM).toQuot L.toQuot :=
  LiftComplex.strictIsometry (L.flatFrom ε hU) (F.projF.mapH (L.flatTo ε hp0)) (L.flat_fg ε hp0 hε hU)
    (L.flat_gf ε hp0 hU) (L.flat_pf ε hp0 hε hU) (L.flat_gp ε hp0) (L.flat_conj ε hp0 hU)

end KaroubiFiltration.QuotPoincare

namespace KaroubiFiltration.QuotPoincare

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {M : ℤ}

theorem exists_flat (L : F.QuotPoincare M) (hM : 1 ≤ M) (hp0 : L.p.f 0 = 𝟙 _) :
    ∃ (L' : F.QuotPoincare M) (a : L'.C.X 0 ⟶ (Compression.dualComplex A.inv M L'.C).X 0)
      (b : L'.C.X 0 ⟶ L'.C.X 1),
      L'.p.f 0 ≫ (a ≫ L'.φ.f 0 + b ≫ L'.C.d 1 0) ≫ L'.p.f 0 = L'.p.f 0 ∧
        Nonempty (LTheory.SymPoincare.HomotopyIsometry L'.toQuot L.toQuot) := by
  obtain ⟨ψ, -, ⟨H₁⟩, -⟩ := L.poincare
  let ψ' : L.C.X 0 ⟶ L.C.X (M - 0) := F.liftQuotHom (ψ.f 0)
  let h' : L.C.X 0 ⟶ L.C.X 1 := F.liftQuotHom (H₁.hom 0 1)
  have hc := homotopy_comm H₁ 0 (-1) 1 (by simp) (by simp)
  have key : F.proj.F.map (ψ' ≫ L.φ.f 0 - h' ≫ L.C.d 1 0) = F.proj.F.map (𝟙 _) := by
    dsimp only [ψ', h']
    let h0 : F.proj.F.obj (L.C.X (-1)) ⟶ F.proj.F.obj (L.C.X 0) := H₁.hom (-1) 0
    let h1 : F.proj.F.obj (L.C.X 0) ⟶ F.proj.F.obj (L.C.X 1) := H₁.hom 0 1
    let p0 : F.proj.F.obj (L.C.X 0) ⟶ F.proj.F.obj (L.C.X (M - 0)) := ψ.f 0
    rw [Functor.map_sub, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id]
    have hm1 : F.proj.F.map (F.liftQuotHom (ψ.f 0)) = p0 := F.map_liftQuotHom (ψ.f 0)
    have hm2 : F.proj.F.map (F.liftQuotHom (H₁.hom 0 1)) = h1 := F.map_liftQuotHom (H₁.hom 0 1)
    rw [hm1, hm2]
    have hc' : p0 ≫ F.proj.F.map (L.φ.f 0) =
        F.proj.F.map (L.C.d 0 (-1)) ≫ h0 +
          h1 ≫ F.proj.F.map (L.C.d 1 0) +
          F.proj.F.map (L.p.f 0) := hc
    rw [d_neg_one hp0, Functor.map_zero, zero_comp, zero_add, hp0,
      CategoryTheory.Functor.map_id] at hc'
    rw [sub_eq_iff_eq_add, add_comm]
    exact hc'
  have hu : LTheory.FactorsThrough F.U (ψ' ≫ L.φ.f 0 - h' ≫ L.C.d 1 0 - 𝟙 _) :=
    (F.proj_map_eq_iff _ _).mp key
  obtain ⟨σ, hσ, g, hg⟩ := (F.factorsThrough_iff_target _).mp hu
  have hε : σ.idem ≫ σ.idem = σ.idem := Casc.idem_idem σ
  have hεU : LTheory.FactorsThrough F.U σ.idem := LTheory.FactorsThrough.of_mem (F.filt.mem _ σ hσ) σ.πE σ.ιE
  have huε : (ψ' ≫ L.φ.f 0 - h' ≫ L.C.d 1 0 - 𝟙 _) ≫ σ.idem =
      ψ' ≫ L.φ.f 0 - h' ≫ L.C.d 1 0 - 𝟙 _ := by
    rw [hg, assoc, Casc.ιE_idem]
  refine ⟨L.flat σ.idem hp0 hε hεU (by omega), ψ', -h', ?_,
    ⟨L.flatIso σ.idem hp0 hε hεU (by omega)⟩⟩
  have hk : Compression.dualHom A.inv M L.p ≫ L.φ = L.φ := kar_left (dualHom_idem L.p_idem) L.φ_kar
  have h1 : A.inv.star (L.qF σ.idem (M - 0)) ≫ L.φ.f 0 = L.φ.f 0 := by
    rw [L.qF_ne σ.idem (by omega)]
    simpa using congrArg (fun f ↦ f.f 0) hk
  have h2 : L.p.f 1 ≫ L.C.d 1 0 = L.C.d 1 0 := by rw [L.p.comm, hp0, comp_id]
  have h3 : (ψ' ≫ L.φ.f 0 - h' ≫ L.C.d 1 0) ≫ L.qF σ.idem 0 = L.qF σ.idem 0 := by
    have e : ψ' ≫ L.φ.f 0 - h' ≫ L.C.d 1 0 =
        (ψ' ≫ L.φ.f 0 - h' ≫ L.C.d 1 0 - 𝟙 _) + 𝟙 _ := by abel
    rw [e, add_comp, id_comp, qF_zero, hp0, comp_sub, comp_id, huε, sub_self, zero_add]
  show L.qF σ.idem 0 ≫ (ψ' ≫ (A.inv.star (L.qF σ.idem (M - 0)) ≫ L.φ.f 0 ≫ L.qF σ.idem 0) +
    (-h') ≫ (L.p.f 1 ≫ L.C.d 1 0 ≫ L.qF σ.idem 0)) ≫ L.qF σ.idem 0 = L.qF σ.idem 0
  rw [reassoc_of% h1, reassoc_of% h2, neg_comp, ← sub_eq_add_neg, ← assoc ψ', ← assoc h',
    ← sub_comp, h3, qF_idem hp0 hε, qF_idem hp0 hε]

end KaroubiFiltration.QuotPoincare

namespace KaroubiFiltration

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A}

lemma ContractibleMod.of_karHtpyEquiv {D D' : ChainComplex A ℤ} {p : D ⟶ D} {p' : D' ⟶ D'}
    (h : F.ContractibleMod p) (e : LTheory.KarHtpyEquiv p p') : F.ContractibleMod p' := by
  obtain ⟨u, -, hU, ⟨H⟩⟩ := h
  refine ⟨e.g ≫ u ≫ e.f, by simp, fun r ↦ ?_, ⟨?_⟩⟩
  · rw [comp_f, comp_f, ← assoc]; exact ((hU r).comp_left _).comp_right _
  · exact (LTheory.homotopyCongr ((Homotopy.refl e.g).comp (H.comp (Homotopy.refl e.f))) rfl
      (by simp)).trans e.gf

variable {N : ℤ}

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymComplex.exists_sub_of_trunc (X : LTheory.SymComplex A.inv (N + 1))
    (hX : LTheory.IsPoincare F.quot.inv (N + 1) (F.projI.mapH X.p) (F.projI.mapDual X.φ))
    {q : X.bdC ⟶ X.bdC} (e : LTheory.KarHtpyEquiv X.bdP q) (hq : q ≫ q = q) (hs : LTheory.SupportedIn q 0 N) :
    ∃ Q : LTheory.SymPoincare F.sub.inv N, Nonempty (LTheory.KarHtpyEquiv X.bdP (Q.map F.inclI).p) := by
  have hc : F.ContractibleMod (X.bdTBd e hq hs).p :=
    (contractibleMod_bd X.p_idem X.φ_kar X.comm hX).of_karHtpyEquiv e
  obtain ⟨Q, ⟨i⟩⟩ := LTheory.SymPoincare.exists_sub _ hc
  exact ⟨Q, ⟨e.trans i.toKarHtpyEquiv⟩⟩

end KaroubiFiltration

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Triads
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v v' u u'

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

section HTop

variable {D : ChainComplex V ℤ} {f : Compression.dualComplex J N D ⟶ D}

private def hTop (H : Homotopy f 0) (r : ℤ) : D.X (N + 1 - r) ⟶ D.X r :=
  (D.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ H.hom (r - 1) r

lemma hTop_eq (H : Homotopy f 0) (s r : ℤ) (h : s + 1 = r) :
    hTop H r = (D.XIsoOfEq (by omega : N + 1 - r = N - s)).hom ≫ H.hom s r := by
  obtain rfl : s = r - 1 := by omega
  rfl

lemma hTop_comm (H : Homotopy f 0) (r r' : ℤ) (h : (ComplexShape.down ℤ).Rel r r') :
    hTop H r ≫ D.d r r' = ((Compression.dualComplex J (N + 1) D).d r r' ≫ hTop H r' :
      D.X (N + 1 - r) ⟶ D.X r') +
      (D.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega : N + 1 - r = N - r')).hom ≫
        f.f r' := by
  obtain rfl : r = r' + 1 := by simp only [ComplexShape.down_Rel] at h; omega
  have hc : H.hom r' (r' + 1) ≫ D.d (r' + 1) r' = f.f r' -
      (Compression.dualComplex J N D).d r' (r' - 1) ≫ H.hom (r' - 1) r' := by
    rw [H.comm r', dNext_eq _ (show (ComplexShape.down ℤ).Rel r' (r' - 1) by simp),
      prevD_eq _ h, zero_f, add_zero]
    abel
  rw [hTop_eq H r' _ rfl, hTop_eq H (r' - 1) r' (by omega), assoc, hc]
  simp only [dualComplex_d, comp_sub, Linear.units_smul_comp, Linear.comp_units_smul,
    XIsoOfEq_star_d_assoc D (show N + 1 - r' = N - (r' - 1) by omega)
      (show N + 1 - (r' + 1) = N - r' by omega)]
  rw [Int.negOnePow_succ, Units.neg_smul]
  abel

lemma hTop_transpose (H : Homotopy f 0) (hH : LTheory.IsSymmHomotopy J N H) (r : ℤ) :
    (r * (N + 1 - r)).negOnePow •
      (J.star (hTop H (N + 1 - r)) ≫ eqToHom (congrArg D.X (sub_sub_cancel (N + 1) r))) =
      hTop H r := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hH
  have h := congrFun (congrFun hH (r - 1)) r
  rw [hTop_eq H (N - r) (N + 1 - r) (by omega), hTop, ← h]
  simp only [LTheory.transposeHomFamily, bidual_hom_f, J.star_comp, XIsoOfEq, eqToIso.hom, star_eqToHom,
    Linear.comp_units_smul, smul_smul, assoc, eqToHom_trans]
  rw [eqToHom_comp_star_homotopy_hom_assoc H _ _ _ (by omega : N + 1 - r = N - (r - 1)),
    ← Int.negOnePow_add]
  congr 1
  exact negOnePow_eq_of_eq 0 (by ring)

lemma star_hTop (H : Homotopy f 0) (hH : LTheory.IsSymmHomotopy J N H) (a s : ℤ) (h : a + s = N + 1) :
    J.star (hTop H a) = (s * (N + 1 - s)).negOnePow •
      ((D.XIsoOfEq (by omega : a = N + 1 - s)).hom ≫ hTop H s ≫
        (D.XIsoOfEq (by omega : s = N + 1 - a)).hom) := by
  obtain rfl : a = N + 1 - s := by omega
  rw [← hTop_transpose H hH s]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
    one_smul, XIsoOfEq, eqToIso.hom, eqToHom_trans, eqToHom_refl, id_comp, assoc, comp_id]

lemma relTop_eq_hTop {B : ChainComplex V ℤ} {j : B ⟶ D} {φ : Compression.dualComplex J N B ⟶ B}
    (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j) 0) : LTheory.relTop H = hTop H := rfl

end HTop

section CastLemmas

variable {K L : ChainComplex V ℤ}

@[simp]
lemma XIsoOfEq_hom_comp_star_d (K : ChainComplex V ℤ) {b b' : ℤ} (h : b = b') (a : ℤ) :
    (K.XIsoOfEq h).hom ≫ J.star (K.d a b') = J.star (K.d a b) := by
  subst h; simp

@[simp] lemma XIsoOfEq_hom_comp_star_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} (K : ChainComplex.{_lu0, _lu1, 0} V ℤ) {b b' : ℤ} (h : Eq.{1} b b') (a : ℤ) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K a) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} K h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} K a b')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} K a b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.XIsoOfEq_hom_comp_star_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma negOnePow_sub_one (r : ℤ) : (r - 1).negOnePow = -r.negOnePow := by
  rw [Int.negOnePow_sub, Int.negOnePow_one]; simp

lemma star_f_star_d (f : K ⟶ L) (a b : ℤ) :
    J.star (f.f b) ≫ J.star (K.d a b) = J.star (L.d a b) ≫ J.star (f.f a) := by
  rw [← J.star_comp, ← J.star_comp, f.comm]

lemma star_f_star_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} K L) (a b : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K a) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f b)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} K a b)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} L a b)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f a)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_f_star_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_XIsoOfEq_hom' (K : ChainComplex V ℤ) {a b : ℤ} (h : a = b) :
    J.star (K.XIsoOfEq h).hom = (K.XIsoOfEq h.symm).hom := by
  subst h; simp

lemma star_φ_f_eq {C : ChainComplex V ℤ} {φ : Compression.dualComplex J N C ⟶ C} (hφ : LTheory.IsStrictSymm J N φ)
    (a s : ℤ) (h : a + s = N) :
    J.star (φ.f a) = (s * (N - s)).negOnePow •
      ((C.XIsoOfEq (by omega : a = N - s)).hom ≫ φ.f s ≫
        (C.XIsoOfEq (by omega : s = N - a)).hom) := by
  obtain rfl : a = N - s := by omega
  have hs := congrArg (fun g ↦ g.f s) hφ
  simp only [transposeHom_f] at hs
  rw [← hs]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
    one_smul, XIsoOfEq, eqToIso.hom, eqToHom_trans, eqToHom_refl, id_comp, assoc, comp_id]

lemma XIsoOfEq_comp_f_comp_eqToHom (f : K ⟶ L) {n n' : ℤ} (h : n = n') (h' : L.X n' = L.X n) :
    (K.XIsoOfEq h).hom ≫ f.f n' ≫ eqToHom h' = f.f n := by
  subst h; simp

end CastLemmas

section ConeHelpers

variable [HasBinaryBiproducts V] {B D B' D' : ChainComplex V ℤ} {j : B ⟶ D} {j' : B' ⟶ D'}
  {m : B ⟶ B'} {n : D ⟶ D'} (hmn : m ≫ j' = j ≫ n)

@[simp]
lemma star_fstX_comp_star_coneMap_f (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    J.star (fstX j' i k hk) ≫ J.star ((LTheory.coneMap m n hmn).f i) =
      J.star (m.f k) ≫ J.star (fstX j i k hk) := by
  rw [← J.star_comp, ← J.star_comp, coneMap_f_fstX]

@[simp] lemma star_fstX_comp_star_coneMap_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D} {j' : Quiver.Hom.{_lu0, max _lu1 _lu0} B' D'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} B B'} {n : Quiver.Hom.{_lu0, max _lu1 _lu0} D D'} (hmn : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m j') (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} j n)) (i k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j' i k hk)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneMap.{_lu0, _lu1} m n hmn) i)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} m k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i k hk)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_fstX_comp_star_coneMap_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_sndX_comp_star_coneMap_f (i : ℤ) :
    J.star (sndX j' i) ≫ J.star ((LTheory.coneMap m n hmn).f i) = J.star (n.f i) ≫ J.star (sndX j i) := by
  rw [← J.star_comp, ← J.star_comp, coneMap_f_sndX]

@[simp] lemma star_sndX_comp_star_coneMap_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D} {j' : Quiver.Hom.{_lu0, max _lu1 _lu0} B' D'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} B B'} {n : Quiver.Hom.{_lu0, max _lu1 _lu0} D D'} (hmn : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m j') (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} j n)) (i : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j' i)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneMap.{_lu0, _lu1} m n hmn) i)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} n i)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j i)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_sndX_comp_star_coneMap_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma coneMap_eq_of_eq {m' : B ⟶ B'} {n' : D ⟶ D'} (h' : m' ≫ j' = j ≫ n') (hm : m = m')
    (hn : n = n') : LTheory.coneMap m n hmn = LTheory.coneMap m' n' h' := by
  subst hm hn; rfl

end ConeHelpers

lemma isKarEquiv_of_contractible {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} (f : X ⟶ Y)
    (he : Homotopy e 0) (he' : Homotopy e' 0) : LTheory.IsKarEquiv e e' f :=
  ⟨0, by simp, ⟨LTheory.homotopyCongr he'.symm (by simp) rfl⟩, ⟨LTheory.homotopyCongr he.symm (by simp) rfl⟩⟩

protected structure PairData (P : LTheory.SymPoincare J N) where
  D : ChainComplex V ℤ
  pD : D ⟶ D
  pD_idem : pD ≫ pD = pD
  support : LTheory.SupportedIn pD 0 (N + 1)
  j : P.C ⟶ D
  j_kar : P.p ≫ j ≫ pD = j
  δφ : Homotopy (Compression.dualHom J N j ≫ P.φ ≫ j) 0
  δφ_kar : ∀ r r', (Compression.dualHom J N pD).f r ≫ δφ.hom r r' ≫ pD.f r' = δφ.hom r r'
  symm : LTheory.IsSymmHomotopy J N δφ

namespace PairData

variable {P : LTheory.SymPoincare J N} (X : LTheory.PairData P)

@[simp] lemma pD_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (self : HSFormal.LTheory.PairData.{_lu0, _lu1} P), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} self) (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} self)) (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} self) := @HSFormal.LTheory.PairData.pD_idem.{_lu0, _lu1}
@[simp] lemma pD_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (self : HSFormal.LTheory.PairData.{_lu0, _lu1} P) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} self) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairData.pD_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

@[simp]
lemma p_comp_j : P.p ≫ X.j = X.j := kar_left P.p_idem X.j_kar

@[simp]
lemma j_comp_pD : X.j ≫ X.pD = X.j := kar_right X.pD_idem X.j_kar

@[simp]
lemma p_f_comp_j_f (r : ℤ) : P.p.f r ≫ X.j.f r = X.j.f r := by rw [← comp_f, X.p_comp_j]

@[simp] lemma p_f_comp_j_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X) r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairData.p_f_comp_j_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma j_f_comp_pD_f (r : ℤ) : X.j.f r ≫ X.pD.f r = X.j.f r := by rw [← comp_f, X.j_comp_pD]

@[simp] lemma j_f_comp_pD_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X) r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairData.j_f_comp_pD_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_pD_f_comp_star_j_f (r : ℤ) :
    J.star (X.pD.f r) ≫ J.star (X.j.f r) = J.star (X.j.f r) := by
  rw [← J.star_comp, X.j_f_comp_pD_f]

@[simp] lemma star_pD_f_comp_star_j_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X) r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X) r)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X) r)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairData.star_pD_f_comp_star_j_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualHom_pD_comp_δφ_hom (r r' : ℤ) :
    (Compression.dualHom J N X.pD).f r ≫ X.δφ.hom r r' = X.δφ.hom r r' := by
  conv_lhs => rw [← X.δφ_kar]
  rw [← assoc, ← comp_f, ← dualHom_comp, X.pD_idem, X.δφ_kar]

lemma δφ_hom_comp_pD (r r' : ℤ) : X.δφ.hom r r' ≫ X.pD.f r' = X.δφ.hom r r' := by
  conv_lhs => rw [← X.δφ_kar]
  rw [assoc, assoc, ← comp_f, X.pD_idem, X.δφ_kar]

@[simp]
lemma star_pD_comp_relTop (r : ℤ) :
    J.star (X.pD.f (N + 1 - r)) ≫ LTheory.relTop X.δφ r = LTheory.relTop X.δφ r :=
  star_comp_relTop X.δφ X.dualHom_pD_comp_δφ_hom r

@[simp] lemma star_pD_comp_relTop_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X) r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairData.star_pD_comp_relTop.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma relTop_comp_pD (r : ℤ) : LTheory.relTop X.δφ r ≫ X.pD.f r = LTheory.relTop X.δφ r := by
  simp [LTheory.relTop, X.δφ_hom_comp_pD]

@[simp] lemma relTop_comp_pD_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X) r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairData.relTop_comp_pD.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable [HasBinaryBiproducts V]

protected def ofPairOn (Y : LTheory.PairOn P) : LTheory.PairData P :=
  ⟨Y.D, Y.pD, Y.pD_idem, Y.support, Y.j, Y.j_kar, Y.δφ, Y.δφ_kar, Y.symm⟩

@[simp] lemma ofPairOn_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} (HSFormal.LTheory.PairData.ofPairOn.{_lu0, _lu1} Y)) (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Y) := by intros; rfl
@[simp] lemma ofPairOn_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} (HSFormal.LTheory.PairData.ofPairOn.{_lu0, _lu1} Y)) (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} Y) := by intros; rfl
@[simp] lemma ofPairOn_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} (HSFormal.LTheory.PairData.ofPairOn.{_lu0, _lu1} Y)) (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Y) := by intros; rfl
@[simp] lemma ofPairOn_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} (HSFormal.LTheory.PairData.ofPairOn.{_lu0, _lu1} Y)) (HSFormal.LTheory.PairOn.δφ.{_lu0, _lu1} Y) := by intros; rfl
private abbrev coneIdem : LTheory.cone X.j ⟶ LTheory.cone X.j :=
  LTheory.coneMap P.p X.pD (comm_of_kar P.p_idem X.pD_idem X.j_kar)

lemma coneIdem_idem : X.coneIdem ≫ X.coneIdem = X.coneIdem :=
  coneMap_idem _ P.p_idem X.pD_idem

protected def IsPoincare : Prop :=
  LTheory.IsKarEquiv (Compression.dualHom J (N + 1) X.coneIdem) X.pD (LTheory.relDuality X.δφ)

protected abbrev toPairOn (h : X.IsPoincare) : LTheory.PairOn P :=
  ⟨X.D, X.pD, X.pD_idem, X.support, X.j, X.j_kar, X.δφ, X.δφ_kar, X.symm, h⟩

@[simp] lemma toPairOn_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.PairData.IsPoincare.{_lu0, _lu1} X), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.PairData.toPairOn.{_lu0, _lu1} X h)) (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma toPairOn_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.PairData.IsPoincare.{_lu0, _lu1} X), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} (HSFormal.LTheory.PairData.toPairOn.{_lu0, _lu1} X h)) (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma toPairOn_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.PairData.IsPoincare.{_lu0, _lu1} X), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} (HSFormal.LTheory.PairData.toPairOn.{_lu0, _lu1} X h)) (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma toPairOn_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.PairData.IsPoincare.{_lu0, _lu1} X), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.δφ.{_lu0, _lu1} (HSFormal.LTheory.PairData.toPairOn.{_lu0, _lu1} X h)) (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X) := by intros; rfl
lemma isPoincare_ofPairOn (Y : LTheory.PairOn P) : (PairData.ofPairOn Y).IsPoincare := Y.poincare

@[simp]
lemma toPairOn_ofPairOn (Y : LTheory.PairOn P) : (PairData.ofPairOn Y).toPairOn (isPoincare_ofPairOn Y) = Y := rfl

@[simp]
lemma ofPairOn_toPairOn (h : X.IsPoincare) : PairData.ofPairOn (X.toPairOn h) = X := rfl

end PairData

namespace PairData

variable {P : LTheory.SymPoincare J N} (X : LTheory.PairData P)

private def push {E : ChainComplex V ℤ} (i : X.D ⟶ E) :
    Homotopy (Compression.dualHom J N (X.j ≫ i) ≫ P.φ ≫ X.j ≫ i) 0 :=
  LTheory.homotopyCongr ((X.δφ.compRight i).compLeft (Compression.dualHom J N i)) (by simp) (by simp)

@[simp]
lemma push_hom {E : ChainComplex V ℤ} (i : X.D ⟶ E) (r r' : ℤ) :
    (X.push i).hom r r' = (Compression.dualHom J N i).f r ≫ X.δφ.hom r r' ≫ i.f r' := rfl

lemma relTop_push {E : ChainComplex V ℤ} (i : X.D ⟶ E) (r : ℤ) :
    LTheory.relTop (X.push i) r = J.star (i.f (N + 1 - r)) ≫ LTheory.relTop X.δφ r ≫ i.f r := by
  simp only [LTheory.relTop, push_hom, dualHom_f, assoc, star_f_XIsoOfEq_assoc]

end PairData

private def triadCycle {P : LTheory.SymPoincare J N} (X₀ X₁ : LTheory.PairData P) {E : ChainComplex V ℤ}
    (i₀ : X₀.D ⟶ E) (i₁ : X₁.D ⟶ E) (h : X₀.j ≫ i₀ = X₁.j ≫ i₁) :
    Compression.dualComplex J (N + 1) E ⟶ E :=
  LTheory.relTopDiff (X₀.push i₀) (LTheory.homotopyCongr (X₁.push i₁) (by rw [h]) rfl)

lemma triadCycle_f {P : LTheory.SymPoincare J N} (X₀ X₁ : LTheory.PairData P) {E : ChainComplex V ℤ}
    (i₀ : X₀.D ⟶ E) (i₁ : X₁.D ⟶ E) (h : X₀.j ≫ i₀ = X₁.j ≫ i₁) (r : ℤ) :
    (triadCycle X₀ X₁ i₀ i₁ h).f r =
      J.star (i₀.f (N + 1 - r)) ≫ LTheory.relTop X₀.δφ r ≫ i₀.f r -
        J.star (i₁.f (N + 1 - r)) ≫ LTheory.relTop X₁.δφ r ≫ i₁.f r := by
  rw [triadCycle, relTopDiff_f, ← X₀.relTop_push, ← X₁.relTop_push]
  rfl

protected structure TriadOn {P : LTheory.SymPoincare J N} (X₀ X₁ : LTheory.PairData P) where
  E : ChainComplex V ℤ
  pE : E ⟶ E
  pE_idem : pE ≫ pE = pE
  support : LTheory.SupportedIn pE 0 (N + 1 + 1)
  i₀ : X₀.D ⟶ E
  i₀_kar : X₀.pD ≫ i₀ ≫ pE = i₀
  i₁ : X₁.D ⟶ E
  i₁_kar : X₁.pD ≫ i₁ ≫ pE = i₁
  comm : X₀.j ≫ i₀ = X₁.j ≫ i₁
  δφ : Homotopy (triadCycle X₀ X₁ i₀ i₁ comm) 0
  δφ_kar : ∀ r r', (Compression.dualHom J (N + 1) pE).f r ≫ δφ.hom r r' ≫ pE.f r' = δφ.hom r r'
  symm : LTheory.IsSymmHomotopy J (N + 1) δφ

namespace TriadOn

variable {P : LTheory.SymPoincare J N} {X₀ X₁ : LTheory.PairData P} (T : LTheory.TriadOn X₀ X₁)

@[simp] lemma pE_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (self : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.TriadOn.pE.{_lu0, _lu1} self) (HSFormal.LTheory.TriadOn.pE.{_lu0, _lu1} self)) (HSFormal.LTheory.TriadOn.pE.{_lu0, _lu1} self) := @HSFormal.LTheory.TriadOn.pE_idem.{_lu0, _lu1}

@[simp]
lemma pD_comp_i₀ : X₀.pD ≫ T.i₀ = T.i₀ := kar_left X₀.pD_idem T.i₀_kar

@[simp]
lemma i₀_comp_pE : T.i₀ ≫ T.pE = T.i₀ := kar_right T.pE_idem T.i₀_kar

@[simp]
lemma pD_comp_i₁ : X₁.pD ≫ T.i₁ = T.i₁ := kar_left X₁.pD_idem T.i₁_kar

@[simp]
lemma i₁_comp_pE : T.i₁ ≫ T.pE = T.i₁ := kar_right T.pE_idem T.i₁_kar

lemma comm_f (r : ℤ) : X₀.j.f r ≫ T.i₀.f r = X₁.j.f r ≫ T.i₁.f r := by
  rw [← comp_f, T.comm, comp_f]

protected abbrev top (r : ℤ) : T.E.X (N + 1 + 1 - r) ⟶ T.E.X r := hTop T.δφ r

lemma top_comm (r r' : ℤ) (h : (ComplexShape.down ℤ).Rel r r') :
    T.top r ≫ T.E.d r r' = ((Compression.dualComplex J (N + 1 + 1) T.E).d r r' ≫ T.top r' :
      T.E.X (N + 1 + 1 - r) ⟶ T.E.X r') +
      (T.E.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h; omega :
        N + 1 + 1 - r = N + 1 - r')).hom ≫
        (triadCycle X₀ X₁ T.i₀ T.i₁ T.comm).f r' :=
  hTop_comm T.δφ r r' h

variable [HasBinaryBiproducts V]

private abbrev coneIdem₀ : LTheory.cone T.i₀ ⟶ LTheory.cone T.i₀ :=
  LTheory.coneMap X₀.pD T.pE (comm_of_kar X₀.pD_idem T.pE_idem T.i₀_kar)

private abbrev coneIdem₁ : LTheory.cone T.i₁ ⟶ LTheory.cone T.i₁ :=
  LTheory.coneMap X₁.pD T.pE (comm_of_kar X₁.pD_idem T.pE_idem T.i₁_kar)

private def ΨF (r : ℤ) : (Compression.dualComplex J (N + 1 + 1) (LTheory.cone T.i₀)).X r ⟶ (LTheory.cone T.i₁).X r :=
  J.star (inrX T.i₀ (N + 1 + 1 - r)) ≫ (T.top r ≫ inrX T.i₁ r +
      J.star (T.i₁.f (N + 1 + 1 - r)) ≫
        (X₁.D.XIsoOfEq (by omega : N + 1 + 1 - r = N + 1 - (r - 1))).hom ≫
          LTheory.relTop X₁.δφ (r - 1) ≫ inlX T.i₁ (r - 1) r (down_rel_pred r)) +
    J.star (inlX T.i₀ (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r)) ≫
      ((r + 1).negOnePow • (LTheory.relTop X₀.δφ r ≫ T.i₀.f r ≫ inrX T.i₁ r) +
        r.negOnePow • (J.star (X₀.j.f (N + 1 - r)) ≫
          (P.C.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ P.φ.f (r - 1) ≫
            X₁.j.f (r - 1) ≫ inlX T.i₁ (r - 1) r (down_rel_pred r)))

@[simp]
lemma star_sndX_ΨF (r : ℤ) :
    J.star (sndX T.i₀ (N + 1 + 1 - r)) ≫ T.ΨF r = T.top r ≫ inrX T.i₁ r +
      J.star (T.i₁.f (N + 1 + 1 - r)) ≫
        (X₁.D.XIsoOfEq (by omega : N + 1 + 1 - r = N + 1 - (r - 1))).hom ≫
          LTheory.relTop X₁.δφ (r - 1) ≫ inlX T.i₁ (r - 1) r (down_rel_pred r) := by
  simp [ΨF]

@[simp] lemma star_sndX_ΨF_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T)) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.ΨF.{_lu0, _lu1} T r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.top.{_lu0, _lu1} T r) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X₁) (Decidable.byContradiction fun (a : ¬Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) (HSub.hSub.{0, 0, 0} r 1))) => HSFormal.LTheory.TriadOn.ΨF._proof_1 r a))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X₁) (HSub.hSub.{0, 0, 0} r 1)) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} r 1) r (HSFormal.LTheory.down_rel_pred r)))))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_sndX_ΨF.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fstX_ΨF (r k : ℤ) (hk : (ComplexShape.down ℤ).Rel (N + 1 + 1 - r) k) :
    J.star (fstX T.i₀ (N + 1 + 1 - r) k hk) ≫ T.ΨF r =
      (X₀.D.XIsoOfEq (by simp at hk; omega : k = N + 1 - r)).hom ≫
      ((r + 1).negOnePow • (LTheory.relTop X₀.δφ r ≫ T.i₀.f r ≫ inrX T.i₁ r) +
        r.negOnePow • (J.star (X₀.j.f (N + 1 - r)) ≫
          (P.C.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ P.φ.f (r - 1) ≫
            X₁.j.f (r - 1) ≫ inlX T.i₁ (r - 1) r (down_rel_pred r))) := by
  obtain rfl : k = N + 1 - r := by simp at hk; omega
  simp [ΨF]

@[simp] lemma star_fstX_ΨF_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (r k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r) k) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T)) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r) k hk)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.ΨF.{_lu0, _lu1} T r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X₀) (Decidable.byContradiction fun (a : ¬Eq.{1} k (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)) => HSFormal.LTheory.TriadOn.star_fstX_ΨF._proof_1 r k (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r) k) hk) a))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HAdd.hAdd.{_lu0, _lu0, _lu0} (HSMul.hSMul.{0, _lu0, _lu0} (HAdd.hAdd.{0, 0, 0} r 1).negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X₀) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) r) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) r)))) (HSMul.hSMul.{0, _lu0, _lu0} r.negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X₀) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) (Decidable.byContradiction fun (a : ¬Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r) (HSub.hSub.{0, 0, 0} N (HSub.hSub.{0, 0, 0} r 1))) => HSFormal.LTheory.hTop._proof_1 r a))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (HSub.hSub.{0, 0, 0} r 1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X₁) (HSub.hSub.{0, 0, 0} r 1)) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} r 1) r (HSFormal.LTheory.down_rel_pred r)))))))) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_fstX_ΨF.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] in
@[simp]
lemma pD_f_comp_i₀_f (r : ℤ) : X₀.pD.f r ≫ T.i₀.f r = T.i₀.f r := by rw [← comp_f, T.pD_comp_i₀]

omit [HasBinaryBiproducts V] in
@[simp]
lemma i₀_f_comp_pE_f (r : ℤ) : T.i₀.f r ≫ T.pE.f r = T.i₀.f r := by rw [← comp_f, T.i₀_comp_pE]

@[simp] lemma i₀_f_comp_pE_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.E.{_lu0, _lu1} T) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.pE.{_lu0, _lu1} T) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.i₀_f_comp_pE_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] in
@[simp]
lemma pD_f_comp_i₁_f (r : ℤ) : X₁.pD.f r ≫ T.i₁.f r = T.i₁.f r := by rw [← comp_f, T.pD_comp_i₁]

omit [HasBinaryBiproducts V] in
@[simp]
lemma i₁_f_comp_pE_f (r : ℤ) : T.i₁.f r ≫ T.pE.f r = T.i₁.f r := by rw [← comp_f, T.i₁_comp_pE]

omit [HasBinaryBiproducts V] in
@[simp]
lemma star_pE_f_comp_star_i₀_f (r : ℤ) :
    J.star (T.pE.f r) ≫ J.star (T.i₀.f r) = J.star (T.i₀.f r) := by
  rw [← J.star_comp, T.i₀_f_comp_pE_f]

omit [HasBinaryBiproducts V] in
@[simp]
lemma star_pE_f_comp_star_i₁_f (r : ℤ) :
    J.star (T.pE.f r) ≫ J.star (T.i₁.f r) = J.star (T.i₁.f r) := by
  rw [← J.star_comp, T.i₁_f_comp_pE_f]

@[simp] lemma star_pE_f_comp_star_i₁_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X₁) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.pE.{_lu0, _lu1} T) r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) r)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) r)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_pE_f_comp_star_i₁_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] in
lemma dualHom_pE_comp_δφ_hom (r r' : ℤ) :
    (Compression.dualHom J (N + 1) T.pE).f r ≫ T.δφ.hom r r' = T.δφ.hom r r' := by
  conv_lhs => rw [← T.δφ_kar]
  rw [← assoc, ← comp_f, ← dualHom_comp, T.pE_idem, T.δφ_kar]

omit [HasBinaryBiproducts V] in
lemma δφ_hom_comp_pE (r r' : ℤ) : T.δφ.hom r r' ≫ T.pE.f r' = T.δφ.hom r r' := by
  conv_lhs => rw [← T.δφ_kar]
  rw [assoc, assoc, ← comp_f, T.pE_idem, T.δφ_kar]

omit [HasBinaryBiproducts V] in
@[simp]
lemma star_pE_comp_top (r : ℤ) : J.star (T.pE.f (N + 1 + 1 - r)) ≫ T.top r = T.top r := by
  rw [TriadOn.top, hTop, star_f_XIsoOfEq_assoc, ← dualHom_f, T.dualHom_pE_comp_δφ_hom]

@[simp] lemma star_pE_comp_top_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.E.{_lu0, _lu1} T) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.pE.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.top.{_lu0, _lu1} T r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.top.{_lu0, _lu1} T r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_pE_comp_top.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] in
@[simp]
lemma top_comp_pE (r : ℤ) : T.top r ≫ T.pE.f r = T.top r := by
  rw [TriadOn.top, hTop, assoc, T.δφ_hom_comp_pE]

@[simp] lemma top_comp_pE_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.E.{_lu0, _lu1} T) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.top.{_lu0, _lu1} T r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.pE.{_lu0, _lu1} T) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.top.{_lu0, _lu1} T r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.top_comp_pE.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] in
lemma star_i₁_star_j₁ (x : ℤ) : J.star (T.i₁.f x) ≫ J.star (X₁.j.f x) =
    J.star (T.i₀.f x) ≫ J.star (X₀.j.f x) := by
  rw [← J.star_comp, ← J.star_comp, T.comm_f]

lemma star_i₁_star_j₁_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) (x : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) x) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) x)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X₁) x)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) x)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X₀) x)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_i₁_star_j₁.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ΨF_comm (r r' : ℤ) (h : (ComplexShape.down ℤ).Rel r r') :
    T.ΨF r ≫ (LTheory.cone T.i₁).d r r' = (Compression.dualComplex J (N + 1 + 1) (LTheory.cone T.i₀)).d r r' ≫ T.ΨF r' := by
  obtain rfl : r' = r - 1 := by simp only [ComplexShape.down_Rel] at h; omega
  have hi : (ComplexShape.down ℤ).Rel (N + 1 + 1 - (r - 1)) (N + 1 + 1 - r) := by
    simp only [ComplexShape.down_Rel]; omega
  have hφ := P.φ.comm (r - 1) (r - 1 - 1)
  have h₀ := relTop_comm X₀.δφ r (r - 1) h
  have h₁ := relTop_comm X₁.δφ (r - 1) (r - 1 - 1) (down_rel_pred (r - 1))
  have hT := T.top_comm r (r - 1) h
  simp only [dualComplex_d, triadCycle_f, comp_f, dualHom_f] at hφ h₀ h₁ hT
  apply LTheory.cone.ext_star (J := J) T.i₀ (N + 1 + 1 - r) (N + 1 - r) (down_rel_sub (N + 1) r)
  · apply ext_to_X T.i₁ (r - 1) (r - 1 - 1) (down_rel_pred (r - 1))
    · simp only [assoc, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        LTheory.cone.star_fstX_d_assoc T.i₀ _ _ _ hi, star_fstX_ΨF_assoc]
      simp only [homotopyCofiber_d, d_fstX T.i₁ r (r - 1) (r - 1 - 1) h (down_rel_pred (r - 1)),
        neg_comp, comp_neg, assoc, star_fstX_ΨF_assoc, add_comp, Linear.units_smul_comp,
        Linear.comp_units_smul, inrX_fstX_assoc, inlX_fstX_assoc, inrX_fstX, inlX_fstX, zero_comp,
        comp_zero, smul_zero, zero_add, smul_neg, comp_id, Hom.comm, reassoc_of% hφ, XIsoOfEq_rfl,
        Iso.refl_hom, id_comp]
      simp only [XIsoOfEq_hom_comp_star_d_assoc, star_f_star_d_assoc, star_f_XIsoOfEq_assoc,
        XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, star_d_XIsoOfEq_assoc]
    · simp only [assoc, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        LTheory.cone.star_fstX_d_assoc T.i₀ _ _ _ hi, star_fstX_ΨF_assoc]
      simp only [homotopyCofiber_d, d_sndX T.i₁ r (r - 1) h, neg_comp, assoc, star_fstX_ΨF_assoc,
        add_comp, comp_add, Linear.units_smul_comp, Linear.comp_units_smul, inrX_fstX_assoc,
        inlX_fstX_assoc, inrX_sndX, inlX_sndX, inrX_sndX_assoc, inlX_sndX_assoc, zero_comp,
        comp_zero, smul_zero, zero_add, add_zero, smul_neg, comp_id, Hom.comm, reassoc_of% h₀,
        XIsoOfEq_rfl, Iso.refl_hom, id_comp, ← T.comm_f]
      simp only [star_f_XIsoOfEq_assoc, star_d_XIsoOfEq_assoc, Int.negOnePow_succ, sub_add_cancel,
        smul_smul, neg_mul, Int.units_mul_self, one_smul, Units.neg_smul, smul_add]
      abel
  · apply ext_to_X T.i₁ (r - 1) (r - 1 - 1) (down_rel_pred (r - 1))
    · simp only [assoc, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        LTheory.cone.star_sndX_d_assoc T.i₀ _ _ hi, star_sndX_ΨF_assoc]
      simp only [homotopyCofiber_d, d_fstX T.i₁ r (r - 1) (r - 1 - 1) h (down_rel_pred (r - 1)),
        comp_neg, assoc, star_fstX_ΨF_assoc, star_sndX_ΨF_assoc, add_comp, comp_add,
        Linear.units_smul_comp, Linear.comp_units_smul, inrX_fstX_assoc, inlX_fstX_assoc, inrX_fstX,
        inlX_fstX, zero_comp, comp_zero, smul_zero, zero_add, comp_id, h₁]
      simp only [XIsoOfEq_hom_comp_star_d_assoc, star_f_star_d_assoc, star_f_XIsoOfEq_assoc,
        XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, star_d_XIsoOfEq_assoc, star_i₁_star_j₁_assoc,
        negOnePow_sub_one, smul_smul, Int.units_mul_self, one_smul, Units.neg_smul, smul_neg,
        smul_add]
      abel
    · simp only [assoc, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        LTheory.cone.star_sndX_d_assoc T.i₀ _ _ hi, star_sndX_ΨF_assoc]
      simp only [homotopyCofiber_d, d_sndX T.i₁ r (r - 1) h, assoc, star_fstX_ΨF_assoc,
        star_sndX_ΨF_assoc, add_comp, comp_add, Linear.units_smul_comp, Linear.comp_units_smul,
        inrX_fstX_assoc, inlX_fstX_assoc, inrX_sndX, inlX_sndX, inrX_sndX_assoc, inlX_sndX_assoc,
        zero_comp, comp_zero, smul_zero, zero_add, add_zero, comp_id, hT]
      simp only [star_f_XIsoOfEq_assoc, sub_add_cancel, smul_smul, Int.units_mul_self, one_smul,
        smul_add, comp_sub]
      abel

private def Ψ : Compression.dualComplex J (N + 1 + 1) (LTheory.cone T.i₀) ⟶ LTheory.cone T.i₁ where
  f := T.ΨF
  comm' r r' h := T.ΨF_comm r r' h

@[simp]
lemma Ψ_f (r : ℤ) : T.Ψ.f r = T.ΨF r := rfl

lemma Ψ_kar : Compression.dualHom J (N + 1 + 1) T.coneIdem₀ ≫ T.Ψ ≫ T.coneIdem₁ = T.Ψ := by
  have hφ (k : ℤ) {Z : V} (g : P.C.X k ⟶ Z) : P.φ.f k ≫ P.p.f k ≫ g = P.φ.f k ≫ g := by
    rw [← assoc, ← comp_f, P.φ_comp_p]
  ext r
  apply LTheory.cone.ext_star (J := J) T.i₀ (N + 1 + 1 - r) (N + 1 - r) (down_rel_sub (N + 1) r)
  · apply ext_to_X T.i₁ r (r - 1) (down_rel_pred r) <;> simp
  · apply ext_to_X T.i₁ r (r - 1) (down_rel_pred r) <;> simp

private def IsPoincareTop : Prop :=
  LTheory.IsKarEquiv (Compression.dualHom J (N + 1 + 1) T.coneIdem₀) T.coneIdem₁ T.Ψ

protected structure IsPoincare : Prop where
  face₀ : X₀.IsPoincare
  face₁ : X₁.IsPoincare
  top : T.IsPoincareTop

variable {T}

private def pair₀ (h : T.IsPoincare) : LTheory.PairOn P := X₀.toPairOn h.face₀

@[simp] lemma pair₀_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} {T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.TriadOn.IsPoincare.{_lu0, _lu1} T), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.pair₀.{_lu0, _lu1} h)) (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X₀) := by intros; rfl
@[simp] lemma pair₀_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} {T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.TriadOn.IsPoincare.{_lu0, _lu1} T), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.pair₀.{_lu0, _lu1} h)) (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X₀) := by intros; rfl
@[simp] lemma pair₀_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} {T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.TriadOn.IsPoincare.{_lu0, _lu1} T), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.pair₀.{_lu0, _lu1} h)) (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X₀) := by intros; rfl
@[simp] lemma pair₀_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} {T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.TriadOn.IsPoincare.{_lu0, _lu1} T), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.δφ.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.pair₀.{_lu0, _lu1} h)) (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X₀) := by intros; rfl
private def pair₁ (h : T.IsPoincare) : LTheory.PairOn P := X₁.toPairOn h.face₁

@[simp] lemma pair₁_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} {T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.TriadOn.IsPoincare.{_lu0, _lu1} T), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.pair₁.{_lu0, _lu1} h)) (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X₁) := by intros; rfl
@[simp] lemma pair₁_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} {T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.TriadOn.IsPoincare.{_lu0, _lu1} T), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.pair₁.{_lu0, _lu1} h)) (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X₁) := by intros; rfl
@[simp] lemma pair₁_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} {T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.TriadOn.IsPoincare.{_lu0, _lu1} T), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.pair₁.{_lu0, _lu1} h)) (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X₁) := by intros; rfl
@[simp] lemma pair₁_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} {T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (h : HSFormal.LTheory.TriadOn.IsPoincare.{_lu0, _lu1} T), Eq.{_lu0 + 1} (HSFormal.LTheory.PairOn.δφ.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.pair₁.{_lu0, _lu1} h)) (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X₁) := by intros; rfl
lemma nullCobordant_bd (h : T.IsPoincare) : LTheory.NullCobordant P :=
  nullCobordant_iff_nonempty_pairOn.2 ⟨pair₁ h⟩

end TriadOn

section Degenerate

variable [HasBinaryBiproducts V]

private def coneZeroSnd (B D : ChainComplex V ℤ) : LTheory.cone (0 : B ⟶ D) ⟶ D where
  f n := sndX (0 : B ⟶ D) n
  comm' n n' h := by simp [d_sndX (0 : B ⟶ D) n n' h]

@[simp] lemma coneZeroSnd_f.{_lu0, _lu1} {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (B D : ChainComplex.{_lu0, _lu1, 0} V ℤ) (n : ℤ) : (HSFormal.LTheory.coneZeroSnd B D).f n = HomologicalComplex.homotopyCofiber.sndX (0 : B ⟶ D) n := rfl
@[simp]
lemma inr_comp_coneZeroSnd (B D : ChainComplex V ℤ) : inr (0 : B ⟶ D) ≫ coneZeroSnd B D = 𝟙 D := by
  ext n; simp

@[simp] lemma inr_comp_coneZeroSnd_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (B D : ChainComplex.{_lu0, _lu1, 0} V ℤ) {Z : HomologicalComplex.{_lu0, _lu1, 0} V (ComplexShape.down.{0} ℤ)} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} D Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HomologicalComplex.homotopyCofiber.inr.{_lu0, _lu1, 0} 0) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.coneZeroSnd.{_lu0, _lu1} B D) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inr_comp_coneZeroSnd.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma coneMap_zero_eq {B D : ChainComplex V ℤ} (p : D ⟶ D) :
    LTheory.coneMap (j := (0 : B ⟶ D)) (j' := (0 : B ⟶ D)) 0 p (by simp) =
      coneZeroSnd B D ≫ p ≫ inr (0 : B ⟶ D) := by
  ext n
  rw [coneMap_f _ n (n - 1) (down_rel_pred n)]
  simp

lemma isKarEquiv_inr_zero {B D : ChainComplex V ℤ} {p : D ⟶ D} (hp : p ≫ p = p) :
    LTheory.IsKarEquiv p (LTheory.coneMap (j := (0 : B ⟶ D)) (j' := (0 : B ⟶ D)) 0 p (by simp))
      (p ≫ inr (0 : B ⟶ D)) := by
  rw [coneMap_zero_eq]
  have hp' : p ≫ p ≫ inr (0 : B ⟶ D) = p ≫ inr (0 : B ⟶ D) := by rw [reassoc_of% hp]
  refine ⟨coneZeroSnd B D ≫ p, by simp [hp], ⟨Homotopy.ofEq ?_⟩, ⟨Homotopy.ofEq ?_⟩⟩
  · simp [hp']
  · simp [hp]

variable {P : LTheory.SymPoincare J N}

namespace TriadOn

private def cylinder (X : LTheory.PairData P) : LTheory.TriadOn X X where
  E := X.D
  pE := X.pD
  pE_idem := X.pD_idem
  support := X.support.mono le_rfl (by omega)
  i₀ := X.pD
  i₀_kar := by simp
  i₁ := X.pD
  i₁_kar := by simp
  comm := rfl
  δφ := Homotopy.ofEq (by ext r; simp [triadCycle_f])
  δφ_kar r r' := by simp [Homotopy.ofEq]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    funext r r'
    simp [Homotopy.ofEq, LTheory.transposeHomFamily]

@[simp] lemma cylinder_E.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.TriadOn.E.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.cylinder.{_lu0, _lu1} X)) (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma cylinder_i₀.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.cylinder.{_lu0, _lu1} X)) (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma cylinder_i₁.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.cylinder.{_lu0, _lu1} X)) (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma cylinder_pE.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.TriadOn.pE.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.cylinder.{_lu0, _lu1} X)) (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma cylinder_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.TriadOn.δφ.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.cylinder.{_lu0, _lu1} X)) (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.cylinder._proof_5.{_lu0, _lu1} X)) := by intros; rfl
private def coneIdemContraction (X : LTheory.PairData P) :
    Homotopy (LTheory.coneMap (j := X.pD) (j' := X.pD) X.pD X.pD (by simp)) 0 :=
  LTheory.homotopyCongr (LTheory.coneNullHomotopy X.pD X.pD X.pD)
    (coneMap_eq_of_eq _ _ (by simp) (by simp)) rfl

lemma cylinder_isPoincareTop (X : LTheory.PairData P) : (cylinder X).IsPoincareTop :=
  isKarEquiv_of_contractible _
    (LTheory.homotopyCongr (Compression.dualHomotopy J (N + 1 + 1) (coneIdemContraction X)) rfl (dualHom_zero _ _))
    (coneIdemContraction X)

lemma cylinder_isPoincare {X : LTheory.PairData P} (h : X.IsPoincare) : (cylinder X).IsPoincare :=
  ⟨h, h, cylinder_isPoincareTop X⟩

end TriadOn

namespace PairData

protected abbrev zero (P : LTheory.SymPoincare J N) : LTheory.PairData P where
  D := P.C
  pD := 0
  pD_idem := by simp
  support _ _ := rfl
  j := 0
  j_kar := by simp
  δφ := Homotopy.ofEq (by simp)
  δφ_kar r r' := by simp [Homotopy.ofEq]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    funext r r'
    simp [Homotopy.ofEq, LTheory.transposeHomFamily]

@[simp] lemma zero_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} (HSFormal.LTheory.PairData.zero.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma zero_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} (HSFormal.LTheory.PairData.zero.{_lu0, _lu1} P)) 0 := by intros; rfl
@[simp] lemma zero_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} (HSFormal.LTheory.PairData.zero.{_lu0, _lu1} P)) 0 := by intros; rfl
@[simp] lemma zero_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} (HSFormal.LTheory.PairData.zero.{_lu0, _lu1} P)) (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.zero._proof_4.{_lu0, _lu1} P)) := by intros; rfl
omit [HasBinaryBiproducts V] in
@[simp]
lemma relTop_zero_δφ (r : ℤ) : LTheory.relTop (PairData.zero P).δφ r = 0 := by
  simp [LTheory.relTop, Homotopy.ofEq]

lemma zero_isPoincare (hP : P.p = 0) : (PairData.zero P).IsPoincare := by
  have h0 : (PairData.zero P).coneIdem = 0 := by
    rw [coneIdem, ← coneMap_zero]
    exact coneMap_eq_of_eq _ _ hP rfl
  rw [PairData.IsPoincare, h0, dualHom_zero]
  exact ⟨0, by simp, ⟨Homotopy.ofEq (by simp)⟩, ⟨Homotopy.ofEq (by simp)⟩⟩

end PairData

namespace TriadOn

variable {X₀ : LTheory.PairData P} {E : ChainComplex V ℤ} (i : X₀.D ⟶ E)

omit [HasBinaryBiproducts V] in

lemma triadCycle_zero_f (h : X₀.j ≫ i = (LTheory.PairData.zero P).j ≫ 0) (r : ℤ) :
    (triadCycle X₀ (LTheory.PairData.zero P) i 0 h).f r =
      J.star (i.f (N + 1 - r)) ≫ LTheory.relTop X₀.δφ r ≫ i.f r := by
  simp [triadCycle_f]

omit [HasBinaryBiproducts V] in

private def ofRel (pE : E ⟶ E) (hpE : pE ≫ pE = pE) (hs : LTheory.SupportedIn pE 0 (N + 1 + 1))
    (hi_kar : X₀.pD ≫ i ≫ pE = i) (hi : X₀.j ≫ i = 0)
    (H : ∀ r r', (Compression.dualComplex J (N + 1) E).X r ⟶ E.X r')
    (H_shape : ∀ r r', ¬ (ComplexShape.down ℤ).Rel r' r → H r r' = 0)
    (H_comm : ∀ r, J.star (i.f (N + 1 - r)) ≫ LTheory.relTop X₀.δφ r ≫ i.f r =
      (Compression.dualComplex J (N + 1) E).d r (r - 1) ≫ H (r - 1) r + H r (r + 1) ≫ E.d (r + 1) r)
    (H_kar : ∀ r r', (Compression.dualHom J (N + 1) pE).f r ≫ H r r' ≫ pE.f r' = H r r')
    (H_symm : LTheory.transposeHomFamily J (N + 1) (C := E) (D := E) H = H) :
    LTheory.TriadOn X₀ (LTheory.PairData.zero P) where
  E := E
  pE := pE
  pE_idem := hpE
  support := hs
  i₀ := i
  i₀_kar := hi_kar
  i₁ := 0
  i₁_kar := by simp
  comm := by simp [hi]
  δφ :=
    { hom := H
      zero := H_shape
      comm r := by
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
          prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp), triadCycle_zero_f,
          H_comm r, zero_f, add_zero] }
  δφ_kar := H_kar
  symm := by rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]; exact H_symm

omit [HasBinaryBiproducts V] in
@[simp]
lemma ofRel_i₀ (pE : E ⟶ E) (hpE hs hi_kar hi H H_shape H_comm H_kar H_symm) :
    (ofRel (X₀ := X₀) i pE hpE hs hi_kar hi H H_shape H_comm H_kar H_symm).i₀ = i := rfl

omit [HasBinaryBiproducts V] in
lemma ofRel_δφ_hom (pE : E ⟶ E) (hpE hs hi_kar hi H H_shape H_comm H_kar H_symm) :
    (ofRel (X₀ := X₀) i pE hpE hs hi_kar hi H H_shape H_comm H_kar H_symm).δφ.hom = H := rfl

end TriadOn

namespace PairData

omit [HasBinaryBiproducts V] in

private def closedHom (Q : LTheory.SymPoincare J (N + 1)) (i k : ℤ) : (Compression.dualComplex J N Q.C).X i ⟶ Q.C.X k :=
  if h : i + 1 = k then (Q.C.XIsoOfEq (by omega : N - i = N + 1 - k)).hom ≫ Q.φ.f k else 0

omit [HasBinaryBiproducts V] in
lemma closedHom_eq (Q : LTheory.SymPoincare J (N + 1)) (i k : ℤ) (h : i + 1 = k) :
    closedHom Q i k = (Q.C.XIsoOfEq (by omega : N - i = N + 1 - k)).hom ≫ Q.φ.f k := dif_pos h

omit [HasBinaryBiproducts V] in
lemma closedHom_eq_zero (Q : LTheory.SymPoincare J (N + 1)) (i k : ℤ) (h : ¬ i + 1 = k) :
    closedHom Q i k = 0 := dif_neg h

omit [HasBinaryBiproducts V] in

lemma star_φ_f_XIsoOfEq {M : ℤ} {C : ChainComplex V ℤ} (φ : Compression.dualComplex J M C ⟶ C) {a a' : ℤ}
    (h : a = a') (h' : M - a = M - a') :
    J.star (φ.f a) ≫ (C.XIsoOfEq h').hom = (C.XIsoOfEq h).hom ≫ J.star (φ.f a') := by
  subst h; simp

lemma star_φ_f_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {M : ℤ} {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J M C) C) {a a' : ℤ} (h : Eq.{1} a a') (h' : Eq.{1} (HSub.hSub.{0, 0, 0} M a) (HSub.hSub.{0, 0, 0} M a')) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C (HSub.hSub.{0, 0, 0} M a')) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} φ a)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} C h')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} C h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} φ a')) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairData.star_φ_f_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] in
lemma closedHom_symm (Q : LTheory.SymPoincare J (N + 1)) :
    LTheory.transposeHomFamily J N (C := Q.C) (D := Q.C) (closedHom Q) = closedHom Q := by
  funext r k
  by_cases h : r + 1 = k
  · subst h
    have hs := congrArg (fun f ↦ f.f (r + 1)) Q.symm
    simp only [transposeHom_f] at hs
    conv_rhs => rw [closedHom_eq Q r (r + 1) rfl, ← hs]
    simp only [LTheory.transposeHomFamily, closedHom_eq Q (N - (r + 1)) (N - r) (by omega), bidual_hom_f,
      J.star_comp, star_XIsoOfEq_hom', Linear.comp_units_smul, smul_smul, assoc]
    rw [← star_φ_f_XIsoOfEq_assoc Q.φ (by omega : N - r = N + 1 - (r + 1)) (by omega),
      ← Int.negOnePow_add]
    simp only [XIsoOfEq, eqToIso.hom, eqToHom_trans]
    congr 2
    ring
  · simp [LTheory.transposeHomFamily, closedHom_eq_zero Q _ _ (by omega : ¬ N - k + 1 = N - r),
      closedHom_eq_zero Q r k h]

private abbrev ofClosed (Q : LTheory.SymPoincare J (N + 1)) : LTheory.PairData (LTheory.SymPoincare.zero (J := J) (N := N) Q.C) where
  D := Q.C
  pD := Q.p
  pD_idem := Q.p_idem
  support := Q.support
  j := 0
  j_kar := by simp
  δφ :=
    { hom := closedHom Q
      zero i k h := closedHom_eq_zero Q i k (by simp only [ComplexShape.down_Rel] at h; omega)
      comm i := by
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
          prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp),
          closedHom_eq Q (i - 1) i (by omega), closedHom_eq Q i (i + 1) rfl]
        have hφ := Q.φ.comm (i + 1) i
        simp only [dualComplex_d] at hφ
        simp only [LTheory.SymPoincare.zero_φ, comp_zero, zero_f, add_zero, dualComplex_d, assoc,
          Linear.units_smul_comp, hφ, star_d_XIsoOfEq_assoc, Int.negOnePow_succ, Units.neg_smul,
          neg_comp, comp_neg, Linear.comp_units_smul, XIsoOfEq_hom_comp_star_d_assoc]
        abel }
  δφ_kar r k := by
    by_cases h : r + 1 = k
    · simp only [closedHom_eq Q r k h, dualHom_f, assoc, star_f_XIsoOfEq_assoc]
      rw [← assoc (J.star _), ← dualHom_f, ← comp_f, Q.dualHom_p_comp_φ, ← comp_f, Q.φ_comp_p]
    · simp [closedHom_eq_zero Q r k h]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    exact closedHom_symm Q

@[simp] lemma ofClosed_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} (HSFormal.LTheory.PairData.ofClosed.{_lu0, _lu1} Q)) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) := by intros; rfl
@[simp] lemma ofClosed_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} (HSFormal.LTheory.PairData.ofClosed.{_lu0, _lu1} Q)) 0 := by intros; rfl
@[simp] lemma ofClosed_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.PairData.pD.{_lu0, _lu1} (HSFormal.LTheory.PairData.ofClosed.{_lu0, _lu1} Q)) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} Q) := by intros; rfl
@[simp] lemma ofClosed_δφ_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (i k : ℤ), Eq.{_lu0 + 1} (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} (HSFormal.LTheory.PairData.ofClosed.{_lu0, _lu1} Q)) i k) (HSFormal.LTheory.PairData.closedHom.{_lu0, _lu1} Q i k) := by intros; rfl
omit [HasBinaryBiproducts V] in
@[simp]
lemma relTop_ofClosed (Q : LTheory.SymPoincare J (N + 1)) (r : ℤ) :
    LTheory.relTop (ofClosed Q).δφ r = Q.φ.f r := by
  change (Q.C.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ closedHom Q (r - 1) r = _
  rw [closedHom_eq Q (r - 1) r (by omega)]
  simp

lemma relDuality_ofClosed (Q : LTheory.SymPoincare J (N + 1)) :
    LTheory.relDuality (ofClosed Q).δφ = Compression.dualHom J (N + 1) (inr (0 : Q.C ⟶ Q.C)) ≫ Q.φ := by
  ext r
  simp [relDuality_f]; erw [relTop_ofClosed]

theorem isPoincare_ofClosed (Q : LTheory.SymPoincare J (N + 1)) : (ofClosed Q).IsPoincare := by
  rw [PairData.IsPoincare, relDuality_ofClosed]
  have hc : (ofClosed Q).coneIdem =
      LTheory.coneMap (j := (0 : Q.C ⟶ Q.C)) (j' := (0 : Q.C ⟶ Q.C)) 0 Q.p (by simp) := rfl
  rw [hc]
  have h₁ := (isKarEquiv_inr_zero (B := Q.C) Q.p_idem).dualHom (J := J) (N := N + 1)
  refine (h₁.comp Q.poincare (dualHom_idem (coneMap_idem _ (by simp) Q.p_idem))
    (dualHom_idem Q.p_idem) Q.p_idem).of_eq ?_
  rw [dualHom_comp, assoc, Q.dualHom_p_comp_φ]

end PairData

namespace TriadOn

private abbrev ofPair (Y : LTheory.SymPair J (N + 1)) :
    LTheory.TriadOn (LTheory.PairData.ofClosed Y.bd)
      (LTheory.PairData.zero (LTheory.SymPoincare.zero (J := J) (N := N) Y.bd.C)) where
  E := Y.D
  pE := Y.pD
  pE_idem := Y.pD_idem
  support := Y.support
  i₀ := Y.j
  i₀_kar := Y.j_kar
  i₁ := 0
  i₁_kar := by simp
  comm := by simp
  δφ := LTheory.homotopyCongr Y.δφ (by ext r; simp [triadCycle_f]; erw [LTheory.PairData.relTop_ofClosed]) rfl
  δφ_kar := Y.δφ_kar
  symm := Y.symm

@[simp]
lemma ofPair_E (Y : LTheory.SymPair J (N + 1)) : (ofPair Y).E = Y.D := rfl

@[simp]
lemma ofPair_i₀ (Y : LTheory.SymPair J (N + 1)) : (ofPair Y).i₀ = Y.j := rfl

@[simp]
lemma ofPair_i₁ (Y : LTheory.SymPair J (N + 1)) : (ofPair Y).i₁ = 0 := rfl

@[simp]
lemma ofPair_pE (Y : LTheory.SymPair J (N + 1)) : (ofPair Y).pE = Y.pD := rfl

@[simp]
lemma ofPair_top (Y : LTheory.SymPair J (N + 1)) (r : ℤ) : (ofPair Y).top r = LTheory.relTop Y.δφ r := rfl

lemma Ψ_ofPair (Y : LTheory.SymPair J (N + 1)) :
    (ofPair Y).Ψ = LTheory.relDuality Y.δφ ≫ inr (0 : Y.bd.C ⟶ Y.D) := by
  ext r
  simp [ΨF]; erw [LTheory.PairData.relTop_ofClosed]

lemma ofPair_isPoincareTop (Y : LTheory.SymPair J (N + 1)) : (ofPair Y).IsPoincareTop := by
  rw [IsPoincareTop, Ψ_ofPair]
  refine (Y.poincare.comp (isKarEquiv_inr_zero Y.pD_idem) Y.dualHom_coneIdem_idem Y.pD_idem
    (coneMap_idem _ (by simp) Y.pD_idem)).of_eq ?_
  rw [← assoc, Y.Ψ_comp_pD]

theorem isPoincare_ofPair (Y : LTheory.SymPair J (N + 1)) : (ofPair Y).IsPoincare :=
  ⟨LTheory.PairData.isPoincare_ofClosed _, LTheory.PairData.zero_isPoincare rfl, ofPair_isPoincareTop Y⟩

end TriadOn

end Degenerate

section Lift

variable [HasBinaryBiproducts V] {U : ObjectProperty V} [LTheory.IsAdditiveSub U]

private abbrev subInvIncl (J : Compression.StrictInvolution V) (U : ObjectProperty V) : LTheory.InvFunctor (LTheory.subInv J U) J :=
  ⟨U.ι, fun _ ↦ rfl⟩

omit [HasBinaryBiproducts V] [LTheory.IsAdditiveSub U] in

lemma isKarEquiv_of_map_ι {K L : ChainComplex U.FullSubcategory ℤ} {e : K ⟶ K} {e' : L ⟶ L}
    {f : K ⟶ L}
    (h : LTheory.IsKarEquiv ((U.ι.mapHomologicalComplex _).map e) ((U.ι.mapHomologicalComplex _).map e')
      ((U.ι.mapHomologicalComplex _).map f)) : LTheory.IsKarEquiv e e' f := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  refine ⟨LTheory.liftHom g, ?_, ⟨LTheory.liftHomotopy (LTheory.homotopyCongr H₁ ?_ rfl)⟩,
    ⟨LTheory.liftHomotopy (LTheory.homotopyCongr H₂ ?_ rfl)⟩⟩
  · ext r; exact congrArg (fun φ ↦ φ.f r) hg
  · ext r; rfl
  · ext r; rfl

namespace SymPair

variable (X : LTheory.SymPair J N) (hC : ∀ r, U (X.bd.C.X r)) (hD : ∀ r, U (X.D.X r))

private abbrev liftJ : LTheory.liftComplex U X.bd.C hC ⟶ LTheory.liftComplex U X.D hD := LTheory.liftHom X.j

private def liftδφ :
    Homotopy (Compression.dualHom (LTheory.subInv J U) N (X.liftJ hC hD) ≫ (X.bd.lift hC).φ ≫ X.liftJ hC hD) 0 :=
  LTheory.liftHomotopy (LTheory.homotopyCongr X.δφ (by ext r; rfl) (by ext r; rfl))

omit [LTheory.IsAdditiveSub U] in
lemma liftδφ_hom (r r' : ℤ) : ((X.liftδφ hC hD).hom r r').hom = X.δφ.hom r r' := rfl

omit [LTheory.IsAdditiveSub U] in
lemma relDuality_mapRel_liftδφ :
    LTheory.relDuality ((subInvIncl J U).mapRel (X.liftδφ hC hD)) = LTheory.relDuality X.δφ := by
  ext r
  simp only [relDuality_f, LTheory.relTop]; erw [LTheory.InvFunctor.mapRel_hom, LTheory.InvFunctor.mapDual_f]; rfl

private abbrev liftPD : LTheory.liftComplex U X.D hD ⟶ LTheory.liftComplex U X.D hD := LTheory.liftHom X.pD

omit [LTheory.IsAdditiveSub U] in
lemma liftPD_idem : X.liftPD hD ≫ X.liftPD hD = X.liftPD hD := by
  ext r; exact congrArg (fun f ↦ f.f r) X.pD_idem

omit [LTheory.IsAdditiveSub U] in
lemma liftJ_kar : (X.bd.lift hC).p ≫ X.liftJ hC hD ≫ X.liftPD hD = X.liftJ hC hD := by
  ext r; exact congrArg (fun f ↦ f.f r) X.j_kar

lemma lift_poincare : LTheory.IsKarEquiv (Compression.dualHom (LTheory.subInv J U) (N + 1)
      (LTheory.coneMap (X.bd.lift hC).p (X.liftPD hD)
        (comm_of_kar (X.bd.lift hC).p_idem (X.liftPD_idem hD) (X.liftJ_kar hC hD))))
      (X.liftPD hD) (LTheory.relDuality (X.liftδφ hC hD)) := by
  apply isKarEquiv_of_map_ι
  let α := ((subInvIncl J U).mapDualIso (N + 1) (LTheory.cone (X.liftJ hC hD))) ≪≫
    LTheory.dualIso J (N + 1) (asIso ((subInvIncl J U).coneComparison (X.liftJ hC hD)))
  have h := X.poincare.conjIso α.symm
  convert h using 2
  · rfl
  · rfl
  · apply heq_of_eq
    have e := (subInvIncl J U).coneComparison_comp_map_coneMap (X.liftJ hC hD)
      (comm_of_kar (X.bd.lift hC).p_idem (X.liftPD_idem hD) (X.liftJ_kar hC hD))
    have e' : (subInvIncl J U).mapH (LTheory.coneMap (X.bd.lift hC).p (X.liftPD hD)
        (comm_of_kar (X.bd.lift hC).p_idem (X.liftPD_idem hD) (X.liftJ_kar hC hD))) =
        inv ((subInvIncl J U).coneComparison (X.liftJ hC hD)) ≫ LTheory.coneMap X.bd.p X.pD
          (comm_of_kar X.bd.p_idem X.pD_idem X.j_kar) ≫
            (subInvIncl J U).coneComparison (X.liftJ hC hD) := by
      erw [← cancel_epi ((subInvIncl J U).coneComparison (X.liftJ hC hD)), e,
        IsIso.hom_inv_id_assoc]
      rfl
    have e'' := (subInvIncl J U).dualHom_mapH (N := N + 1) (LTheory.coneMap (X.bd.lift hC).p (X.liftPD hD)
      (comm_of_kar (X.bd.lift hC).p_idem (X.liftPD_idem hD) (X.liftJ_kar hC hD)))
    erw [← cancel_epi ((subInvIncl J U).mapDualIso (N + 1) _).inv,
      ← cancel_mono ((subInvIncl J U).mapDualIso (N + 1) _).hom]
    erw [assoc, ← e'', e', dualHom_comp, dualHom_comp]
    simp only [α, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, dualIso_hom,
      dualIso_inv, asIso_hom, asIso_inv, assoc]
    have key {P Q R R' : ChainComplex V ℤ} (m : P ≅ Q) (f : Q ⟶ R) (g₁ : R ⟶ R') (g₂ : R' ⟶ Q) :
        f ≫ g₁ ≫ g₂ = (m.inv ≫ ((m.hom ≫ f) ≫ g₁ ≫ g₂ ≫ m.inv)) ≫ m.hom := by simp
    exact key _ _ _ _
  · rfl
  · apply heq_of_eq
    have h1 := (subInvIncl J U).dualHom_coneComparison_comp_relDuality (N := N) (X.liftδφ hC hD)
    rw [LTheory.InvFunctor.mapDual_eq (Φ := subInvIncl J U) (LTheory.relDuality (X.liftδφ hC hD))] at h1
    have h2 : (subInvIncl J U).mapH (LTheory.relDuality (X.liftδφ hC hD)) =
        α.hom ≫ LTheory.relDuality ((subInvIncl J U).mapRel (X.liftδφ hC hD)) := by
      simp only [α, Iso.trans_hom, dualIso_hom, asIso_hom, assoc]
      rw [h1, Iso.hom_inv_id_assoc]
    exact h2.trans (congrArg (α.hom ≫ ·) (X.relDuality_mapRel_liftδφ hC hD))

protected def lift : LTheory.SymPair (LTheory.subInv J U) N where
  bd := X.bd.lift hC
  D := LTheory.liftComplex U X.D hD
  pD := X.liftPD hD
  pD_idem := X.liftPD_idem hD
  support r hr := ObjectProperty.hom_ext _ (X.support r hr)
  j := X.liftJ hC hD
  j_kar := X.liftJ_kar hC hD
  δφ := X.liftδφ hC hD
  δφ_kar r r' := ObjectProperty.hom_ext _ (X.δφ_kar r r')
  symm := by
    funext r r'
    apply ObjectProperty.hom_ext
    have h' := congrFun (congrFun X.symm r) r'
    simp only [transposeHomotopy_hom, LTheory.transposeHomFamily, bidual_hom_f] at h'
    erw [transposeHomotopy_hom, LTheory.transposeHomFamily, ObjectProperty.units_smul_hom,
      ObjectProperty.FullSubcategory.comp_hom, bidual_hom_f, ObjectProperty.units_smul_hom,
      ObjectProperty.eqToHom_hom]
    exact h'
  poincare := X.lift_poincare hC hD

@[simp]
lemma lift_bd : (X.lift hC hD).bd = X.bd.lift hC := rfl

lemma map_lift_bd : ((X.lift hC hD).map (subInvIncl J U)).bd = X.bd := rfl

include hD in

theorem nullCobordant_lift : LTheory.NullCobordant (X.bd.lift hC) := ⟨X.lift hC hD, rfl⟩

end SymPair

theorem TriadOn.nullCobordant_lift {P : LTheory.SymPoincare J N} {X₀ X₁ : LTheory.PairData P}
    {T : LTheory.TriadOn X₀ X₁} (h : T.IsPoincare) (hC : ∀ r, U (P.C.X r)) (hD : ∀ r, U (X₁.D.X r)) :
    LTheory.NullCobordant (P.lift hC) :=
  (LTheory.TriadOn.pair₁ h).toPair.nullCobordant_lift hC hD

theorem SymPair.nullCobordant_bdLift {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (X : LTheory.SymPair A.inv N)
    (hU : ∀ r, F.U (X.bd.C.X r)) (hD : ∀ r, F.U (X.D.X r)) : LTheory.NullCobordant (X.bdLift F hU) :=
  X.nullCobordant_lift hU hD

end Lift

namespace PairData

variable {P : LTheory.SymPoincare J N}

protected abbrev neg (X : LTheory.PairData P) : LTheory.PairData P.neg where
  D := X.D
  pD := X.pD
  pD_idem := X.pD_idem
  support := X.support
  j := X.j
  j_kar := X.j_kar
  δφ := LTheory.homotopyCongr (X.δφ.smul (-1 : ℤ)) (by simp) (by simp)
  δφ_kar r r' := by
    change _ ≫ ((-1 : ℤ) • X.δφ.hom r r') ≫ _ = (-1 : ℤ) • X.δφ.hom r r'
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, X.δφ_kar]
  symm := by
    have := X.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at this ⊢
    funext r r'
    simpa [LTheory.transposeHomFamily] using congrFun (congrFun this r) r'

@[simp] lemma neg_D (X : LTheory.PairData P) : X.neg.D = X.D := rfl
@[simp] lemma neg_pD (X : LTheory.PairData P) : X.neg.pD = X.pD := rfl
@[simp] lemma neg_j (X : LTheory.PairData P) : X.neg.j = X.j := rfl

@[simp]
lemma relTop_neg (X : LTheory.PairData P) (r : ℤ) : LTheory.relTop X.neg.δφ r = -LTheory.relTop X.δφ r := by
  simp [LTheory.relTop, PairData.neg]

variable [HasBinaryBiproducts V]

lemma neg_isPoincare {X : LTheory.PairData P} (h : X.IsPoincare) : X.neg.IsPoincare :=
  (X.toPairOn h).toPair.neg.poincare

end PairData

namespace TriadOn

variable {P : LTheory.SymPoincare J N} {X₀ X₁ : LTheory.PairData P} (T : LTheory.TriadOn X₀ X₁)

protected abbrev neg : LTheory.TriadOn X₀.neg X₁.neg where
  E := T.E
  pE := T.pE
  pE_idem := T.pE_idem
  support := T.support
  i₀ := T.i₀
  i₀_kar := T.i₀_kar
  i₁ := T.i₁
  i₁_kar := T.i₁_kar
  comm := T.comm
  δφ := LTheory.homotopyCongr (T.δφ.smul (-1 : ℤ))
    (by ext r; simp only [triadCycle_f, zsmul_f_apply]; erw [LTheory.PairData.relTop_neg, LTheory.PairData.relTop_neg]; simp [neg_comp, comp_neg]; abel) (by simp)
  δφ_kar r r' := by
    change _ ≫ ((-1 : ℤ) • T.δφ.hom r r') ≫ _ = (-1 : ℤ) • T.δφ.hom r r'
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, T.δφ_kar]
  symm := by
    have := T.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at this ⊢
    funext r r'
    simpa [LTheory.transposeHomFamily] using congrFun (congrFun this r) r'

@[simp] lemma neg_E : T.neg.E = T.E := rfl
@[simp] lemma neg_pE : T.neg.pE = T.pE := rfl
@[simp] lemma neg_i₀ : T.neg.i₀ = T.i₀ := rfl
@[simp] lemma neg_i₁ : T.neg.i₁ = T.i₁ := rfl

@[simp]
lemma neg_top (r : ℤ) : T.neg.top r = -T.top r := by
  simp [TriadOn.top, hTop, TriadOn.neg]

variable [HasBinaryBiproducts V]

lemma Ψ_neg : T.neg.Ψ = -T.Ψ := by
  ext r
  simp only [Ψ_f, ΨF, neg_f_apply, neg_top]; erw [LTheory.PairData.relTop_neg, LTheory.PairData.relTop_neg]; simp [neg_comp, comp_neg]; abel

lemma neg_isPoincare {T : LTheory.TriadOn X₀ X₁} (h : T.IsPoincare) : T.neg.IsPoincare :=
  ⟨LTheory.PairData.neg_isPoincare h.face₀, LTheory.PairData.neg_isPoincare h.face₁, by
    rw [IsPoincareTop, Ψ_neg]; exact h.top.neg⟩

end TriadOn

namespace TriadOn

variable {P : LTheory.SymPoincare J N} {X₀ X₁ : LTheory.PairData P} (T : LTheory.TriadOn X₀ X₁)

private abbrev swap : LTheory.TriadOn X₁ X₀ where
  E := T.E
  pE := T.pE
  pE_idem := T.pE_idem
  support := T.support
  i₀ := T.i₁
  i₀_kar := T.i₁_kar
  i₁ := T.i₀
  i₁_kar := T.i₀_kar
  comm := T.comm.symm
  δφ := LTheory.homotopyCongr (T.δφ.smul (-1 : ℤ)) (by ext r; simp [triadCycle_f]) (by simp)
  δφ_kar r r' := by
    change _ ≫ ((-1 : ℤ) • T.δφ.hom r r') ≫ _ = (-1 : ℤ) • T.δφ.hom r r'
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, T.δφ_kar]
  symm := by
    have := T.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at this ⊢
    funext r r'
    simpa [LTheory.transposeHomFamily] using congrFun (congrFun this r) r'

@[simp] lemma swap_E : T.swap.E = T.E := rfl
@[simp] lemma swap_pE : T.swap.pE = T.pE := rfl
@[simp] lemma swap_i₀ : T.swap.i₀ = T.i₁ := rfl
@[simp] lemma swap_i₁ : T.swap.i₁ = T.i₀ := rfl

@[simp]
lemma swap_top (r : ℤ) : T.swap.top r = -T.top r := by
  simp [TriadOn.top, hTop, swap]

lemma top_transpose (r : ℤ) : (r * (N + 1 + 1 - r)).negOnePow •
      (J.star (T.top (N + 1 + 1 - r)) ≫ eqToHom (congrArg T.E.X (sub_sub_cancel (N + 1 + 1) r))) =
      T.top r :=
  hTop_transpose T.δφ T.symm r

variable [HasBinaryBiproducts V]

lemma star_ΨF_comp_sndX (s : ℤ) : J.star (T.ΨF s) ≫ sndX T.i₀ (N + 1 + 1 - s) =
    J.star (T.top s ≫ inrX T.i₁ s +
      J.star (T.i₁.f (N + 1 + 1 - s)) ≫
        (X₁.D.XIsoOfEq (by omega : N + 1 + 1 - s = N + 1 - (s - 1))).hom ≫
          LTheory.relTop X₁.δφ (s - 1) ≫ inlX T.i₁ (s - 1) s (down_rel_pred s)) := by
  rw [← star_sndX_ΨF, J.star_comp, J.star_star]

lemma star_ΨF_comp_sndX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (s : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.E.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) s)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HSFormal.LTheory.TriadOn.ΨF.{_lu0, _lu1} T s)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) s)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.top.{_lu0, _lu1} T s) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) s)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) s))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X₁) (Decidable.byContradiction fun (a : ¬Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) s) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) (HSub.hSub.{0, 0, 0} s 1))) => HSFormal.LTheory.TriadOn.ΨF._proof_1 s a))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X₁) (HSub.hSub.{0, 0, 0} s 1)) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} s 1) s (HSFormal.LTheory.down_rel_pred s))))))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_ΨF_comp_sndX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_ΨF_comp_fstX (s k : ℤ) (hk : (ComplexShape.down ℤ).Rel (N + 1 + 1 - s) k) :
    J.star (T.ΨF s) ≫ fstX T.i₀ (N + 1 + 1 - s) k hk =
      J.star ((X₀.D.XIsoOfEq (by simp at hk; omega : k = N + 1 - s)).hom ≫
      ((s + 1).negOnePow • (LTheory.relTop X₀.δφ s ≫ T.i₀.f s ≫ inrX T.i₁ s) +
        s.negOnePow • (J.star (X₀.j.f (N + 1 - s)) ≫
          (P.C.XIsoOfEq (by omega : N + 1 - s = N - (s - 1))).hom ≫ P.φ.f (s - 1) ≫
            X₁.j.f (s - 1) ≫ inlX T.i₁ (s - 1) s (down_rel_pred s)))) := by
  rw [← star_fstX_ΨF, J.star_comp, J.star_star]

lemma star_ΨF_comp_fstX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {X₀ X₁ : HSFormal.LTheory.PairData.{_lu0, _lu1} P} (T : HSFormal.LTheory.TriadOn.{_lu0, _lu1} X₀ X₁) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (s k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) s) k) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X₀) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HSFormal.LTheory.TriadOn.ΨF.{_lu0, _lu1} T s)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) s) k hk) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.D.{_lu0, _lu1} X₀) (Decidable.byContradiction fun (a : ¬Eq.{1} k (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) s)) => HSFormal.LTheory.TriadOn.star_fstX_ΨF._proof_1 s k (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) s) k) hk) a))) (HAdd.hAdd.{_lu0, _lu0, _lu0} (HSMul.hSMul.{0, _lu0, _lu0} (HAdd.hAdd.{0, 0, 0} s 1).negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairData.δφ.{_lu0, _lu1} X₀) s) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu0, _lu1} T) s) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) s)))) (HSMul.hSMul.{0, _lu0, _lu0} s.negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X₀) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) s))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) (Decidable.byContradiction fun (a : ¬Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) s) (HSub.hSub.{0, 0, 0} N (HSub.hSub.{0, 0, 0} s 1))) => HSFormal.LTheory.hTop._proof_1 s a))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (HSub.hSub.{0, 0, 0} s 1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairData.j.{_lu0, _lu1} X₁) (HSub.hSub.{0, 0, 0} s 1)) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu0, _lu1} T) (HSub.hSub.{0, 0, 0} s 1) s (HSFormal.LTheory.down_rel_pred s)))))))))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_ΨF_comp_fstX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma Ψ_swap : T.swap.Ψ = -LTheory.transposeHom J (N + 1 + 1) T.Ψ := by
  ext r
  apply LTheory.cone.ext_star (J := J) T.swap.i₀ (N + 1 + 1 - r) (N + 1 - r) (down_rel_sub (N + 1) r)
  · apply ext_to_X T.swap.i₁ r (r - 1) (down_rel_pred r)
    · simp only [Ψ_f, neg_f_apply, comp_neg, neg_comp, transposeHom_f, Linear.units_smul_comp,
        Linear.comp_units_smul, assoc]; erw [T.swap.star_fstX_ΨF_assoc]
      erw [eqToHom_fstX (j := T.i₀) (sub_sub_cancel (N + 1 + 1) r) _
        (down_rel_sub (N + 1) (N + 1 + 1 - r)) (down_rel_pred r)]
      rw [T.star_ΨF_comp_fstX_assoc]
      simp [J.star_add, J.star_comp]
      rw [LTheory.cone.star_fstX_inlX'_assoc (J := J) T.i₁,
        star_φ_f_eq P.symm (N + 1 + 1 - r - 1) (r - 1) (by omega)]
      rw [← star_f_XIsoOfEq_assoc]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, assoc,
        XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_comp_f_comp_eqToHom]
      rw [← one_smul ℤˣ (J.star _), ← Units.neg_smul]
      congr 1
      (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
    · simp only [Ψ_f, neg_f_apply, comp_neg, neg_comp, transposeHom_f, Linear.units_smul_comp,
        Linear.comp_units_smul, assoc]; erw [T.swap.star_fstX_ΨF_assoc]
      erw [eqToHom_sndX (j := T.i₀) (sub_sub_cancel (N + 1 + 1) r)]
      rw [T.star_ΨF_comp_sndX_assoc]
      simp [J.star_add, J.star_comp]
      rw [LTheory.cone.star_fstX_inlX'_assoc (J := J) T.i₁, relTop_eq_hTop,
        star_hTop X₁.δφ X₁.symm (N + 1 + 1 - r - 1) r (by omega)]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, assoc, XIsoOfEq,
        eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, id_comp]
      rw [← Units.neg_smul]
      congr 1
      (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
  · apply ext_to_X T.swap.i₁ r (r - 1) (down_rel_pred r)
    · simp only [Ψ_f, neg_f_apply, comp_neg, neg_comp, transposeHom_f, Linear.units_smul_comp,
        Linear.comp_units_smul, assoc]; erw [T.swap.star_sndX_ΨF_assoc]
      erw [eqToHom_fstX (j := T.i₀) (sub_sub_cancel (N + 1 + 1) r) _
        (down_rel_sub (N + 1) (N + 1 + 1 - r)) (down_rel_pred r)]
      rw [T.star_ΨF_comp_fstX_assoc]
      simp [J.star_add, J.star_comp]
      rw [relTop_eq_hTop, star_hTop X₀.δφ X₀.symm (N + 1 + 1 - r) (r - 1) (by omega)]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, assoc, XIsoOfEq,
        eqToIso.hom, eqToHom_trans, eqToHom_refl, comp_id]
      rw [← Units.neg_smul]
      conv_lhs => rw [← one_smul ℤˣ (J.star (T.i₀.f (N + 1 + 1 - r)) ≫ _)]
      congr 1
      (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
    · simp only [Ψ_f, neg_f_apply, comp_neg, neg_comp, transposeHom_f, Linear.units_smul_comp,
        Linear.comp_units_smul, assoc]; erw [T.swap.star_sndX_ΨF_assoc]
      erw [eqToHom_sndX (j := T.i₀) (sub_sub_cancel (N + 1 + 1) r)]
      rw [T.star_ΨF_comp_sndX_assoc]
      simp [J.star_add, J.star_comp]
      exact (T.top_transpose r).symm

lemma swap_isPoincareTop {T : LTheory.TriadOn X₀ X₁} (h : T.IsPoincareTop) : T.swap.IsPoincareTop := by
  rw [IsPoincareTop, Ψ_swap]
  exact (LTheory.IsKarEquiv.transposeHom (coneMap_idem _ X₀.pD_idem T.pE_idem)
    (coneMap_idem _ X₁.pD_idem T.pE_idem) h).neg

theorem swap_isPoincare {T : LTheory.TriadOn X₀ X₁} (h : T.IsPoincare) : T.swap.IsPoincare :=
  ⟨h.face₁, h.face₀, swap_isPoincareTop h.top⟩

end TriadOn

lemma IsKarEquiv.conjIsoRight {X Y Y' : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} {f : X ⟶ Y}
    (h : LTheory.IsKarEquiv e e' f) (β : Y ≅ Y') : LTheory.IsKarEquiv e (β.inv ≫ e' ≫ β.hom) (f ≫ β.hom) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  refine ⟨β.inv ≫ g, by simp [hg], ⟨LTheory.homotopyCongr ((H₁.compLeft β.inv).compRight β.hom)
    (by simp) (by simp)⟩, ⟨LTheory.homotopyCongr H₂ (by simp) rfl⟩⟩

section Map

variable [HasBinaryBiproducts V] {W : Type u'} [Category.{v'} W] [Preadditive W]
  [HasBinaryBiproducts W] {J' : Compression.StrictInvolution W} (Φ : LTheory.InvFunctor J J') {P : LTheory.SymPoincare J N}

namespace PairData

protected abbrev map (X : LTheory.PairData P) : LTheory.PairData (P.map Φ) where
  D := Φ.mapC X.D
  pD := Φ.mapH X.pD
  pD_idem := by rw [← Functor.map_comp, X.pD_idem]
  support r hr := by change Φ.F.map (X.pD.f r) = 0; rw [X.support r hr, Φ.F.map_zero]
  j := Φ.mapH X.j
  j_kar := by simp only [LTheory.SymPoincare.map_p, ← Functor.map_comp, X.j_kar]
  δφ := Φ.mapRel X.δφ
  δφ_kar r r' := by
    rw [LTheory.InvFunctor.mapRel_hom]
    change J'.star (Φ.F.map (X.pD.f (N - r))) ≫ Φ.F.map (X.δφ.hom r r') ≫ Φ.F.map (X.pD.f r') =
      Φ.F.map (X.δφ.hom r r')
    rw [← Φ.map_star, ← Φ.F.map_comp, ← Φ.F.map_comp]
    exact congrArg Φ.F.map (X.δφ_kar r r')
  symm := by
    have e : (Φ.mapRel X.δφ).hom = fun r r' ↦ Φ.F.map (X.δφ.hom r r') :=
      funext₂ fun _ _ ↦ LTheory.InvFunctor.mapRel_hom _ _ _ _
    have hs := X.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hs ⊢
    rw [e, Φ.transposeHomFamily_map, hs]

@[simp] lemma map_D.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu2} P), Eq.{(max _lu3 _lu1) + 1} (HSFormal.LTheory.PairData.D.{_lu1, _lu3} (HSFormal.LTheory.PairData.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapC.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.PairData.D.{_lu0, _lu2} X)) := by intros; rfl
@[simp] lemma map_j.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu2} P), Eq.{_lu1 + 1} (HSFormal.LTheory.PairData.j.{_lu1, _lu3} (HSFormal.LTheory.PairData.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.PairData.j.{_lu0, _lu2} X)) := by intros; rfl
@[simp] lemma map_pD.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu2} P), Eq.{_lu1 + 1} (HSFormal.LTheory.PairData.pD.{_lu1, _lu3} (HSFormal.LTheory.PairData.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.PairData.pD.{_lu0, _lu2} X)) := by intros; rfl
@[simp] lemma map_δφ.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu2} J N} (X : HSFormal.LTheory.PairData.{_lu0, _lu2} P), Eq.{_lu1 + 1} (HSFormal.LTheory.PairData.δφ.{_lu1, _lu3} (HSFormal.LTheory.PairData.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapRel.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.PairData.δφ.{_lu0, _lu2} X)) := by intros; rfl
lemma map_isPoincare {X : LTheory.PairData P} (h : X.IsPoincare) : (X.map Φ).IsPoincare :=
  ((X.toPairOn h).toPair.map Φ).poincare

end PairData

namespace TriadOn

variable {X₀ X₁ : LTheory.PairData P} (T : LTheory.TriadOn X₀ X₁)

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
lemma map_comm : (X₀.map Φ).j ≫ Φ.mapH T.i₀ = (X₁.map Φ).j ≫ Φ.mapH T.i₁ := by
  simp only [LTheory.PairData.map_j, ← Functor.map_comp, T.comm]

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
lemma map_triadCycle :
    (Φ.mapDualIso (N + 1) T.E).inv ≫ Φ.mapH (triadCycle X₀ X₁ T.i₀ T.i₁ T.comm) =
      triadCycle (X₀.map Φ) (X₁.map Φ) (Φ.mapH T.i₀) (Φ.mapH T.i₁) (T.map_comm Φ) := by
  ext r
  rw [comp_f, LTheory.InvFunctor.mapDualIso_inv_f, LTheory.InvFunctor.mapH,
    Functor.mapHomologicalComplex_map_f, triadCycle_f, triadCycle_f,
    LTheory.PairData.map_δφ, LTheory.PairData.map_δφ, LTheory.InvFunctor.relTop_mapRel, LTheory.InvFunctor.relTop_mapRel]
  change 𝟙 (Φ.F.obj (T.E.X (N + 1 - r))) ≫ Φ.F.map (J.star (T.i₀.f (N + 1 - r)) ≫
      LTheory.relTop X₀.δφ r ≫ T.i₀.f r -
      J.star (T.i₁.f (N + 1 - r)) ≫ LTheory.relTop X₁.δφ r ≫ T.i₁.f r) =
    J'.star (Φ.F.map (T.i₀.f (N + 1 - r))) ≫ Φ.F.map (LTheory.relTop X₀.δφ r) ≫ Φ.F.map (T.i₀.f r) -
      J'.star (Φ.F.map (T.i₁.f (N + 1 - r))) ≫ Φ.F.map (LTheory.relTop X₁.δφ r) ≫ Φ.F.map (T.i₁.f r)
  rw [id_comp, Φ.F.map_sub, Φ.F.map_comp, Φ.F.map_comp, Φ.F.map_comp, Φ.F.map_comp,
    Φ.map_star, Φ.map_star]

protected abbrev map : LTheory.TriadOn (X₀.map Φ) (X₁.map Φ) where
  E := Φ.mapC T.E
  pE := Φ.mapH T.pE
  pE_idem := by rw [← Functor.map_comp, T.pE_idem]
  support r hr := by change Φ.F.map (T.pE.f r) = 0; rw [T.support r hr, Φ.F.map_zero]
  i₀ := Φ.mapH T.i₀
  i₀_kar := by simp only [LTheory.PairData.map_pD, ← Functor.map_comp, T.i₀_kar]
  i₁ := Φ.mapH T.i₁
  i₁_kar := by simp only [LTheory.PairData.map_pD, ← Functor.map_comp, T.i₁_kar]
  comm := T.map_comm Φ
  δφ := LTheory.homotopyCongr ((Φ.F.mapHomotopy T.δφ).compLeft (Φ.mapDualIso (N + 1) T.E).inv)
    (T.map_triadCycle Φ) (by rw [Functor.map_zero, comp_zero])
  δφ_kar r r' := by
    have hm : (LTheory.homotopyCongr ((Φ.F.mapHomotopy T.δφ).compLeft (Φ.mapDualIso (N + 1) T.E).inv)
        (T.map_triadCycle Φ) (by rw [Functor.map_zero, comp_zero])).hom r r' =
        Φ.F.map (T.δφ.hom r r') := by
      change 𝟙 (Φ.F.obj (T.E.X (N + 1 - r))) ≫ Φ.F.map (T.δφ.hom r r') = _
      rw [id_comp]
    rw [hm]
    change J'.star (Φ.F.map (T.pE.f (N + 1 - r))) ≫ Φ.F.map (T.δφ.hom r r') ≫ Φ.F.map (T.pE.f r') =
      Φ.F.map (T.δφ.hom r r')
    rw [← Φ.map_star, ← Φ.F.map_comp, ← Φ.F.map_comp]
    exact congrArg Φ.F.map (T.δφ_kar r r')
  symm := by
    have e : ((Φ.F.mapHomotopy T.δφ).compLeft (Φ.mapDualIso (N + 1) T.E).inv).hom =
        fun r r' ↦ Φ.F.map (T.δφ.hom r r') := by
      funext r r'
      change 𝟙 (Φ.F.obj (T.E.X (N + 1 - r))) ≫ Φ.F.map (T.δφ.hom r r') = _
      rw [id_comp]
    have hs := T.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hs ⊢
    change LTheory.transposeHomFamily J' (N + 1)
      ((Φ.F.mapHomotopy T.δφ).compLeft (Φ.mapDualIso (N + 1) T.E).inv).hom =
        ((Φ.F.mapHomotopy T.δφ).compLeft (Φ.mapDualIso (N + 1) T.E).inv).hom
    rw [e, Φ.transposeHomFamily_map, hs]

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
@[simp]
lemma map_i₀ : (T.map Φ).i₀ = Φ.mapH T.i₀ := rfl

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
@[simp]
lemma map_i₁ : (T.map Φ).i₁ = Φ.mapH T.i₁ := rfl

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
@[simp]
lemma map_pE : (T.map Φ).pE = Φ.mapH T.pE := rfl

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
lemma map_δφ_hom (r r' : ℤ) : (T.map Φ).δφ.hom r r' = Φ.F.map (T.δφ.hom r r') := by
  change 𝟙 (Φ.F.obj (T.E.X (N + 1 - r))) ≫ Φ.F.map (T.δφ.hom r r') = _
  rw [id_comp]

omit [HasBinaryBiproducts V] [HasBinaryBiproducts W] in
@[simp]
lemma map_top (r : ℤ) : (T.map Φ).top r = Φ.F.map (T.top r) := by
  simp only [TriadOn.top, hTop, XIsoOfEq, eqToIso.hom, Functor.map_comp, eqToHom_map]; erw [map_δφ_hom]; rfl

lemma dualHom_coneComparison_comp_Ψ :
    Compression.dualHom J' (N + 1 + 1) (Φ.coneComparison T.i₀) ≫ (T.map Φ).Ψ ≫ Φ.coneComparison T.i₁ =
      Φ.mapDual T.Ψ := by
  ext r
  have h₁ : J'.star ((Φ.coneComparison T.i₀).f (N + 1 + 1 - r)) ≫
      J'.star (inrX (Φ.mapH T.i₀) (N + 1 + 1 - r)) =
      (Φ.F.map (J.star (inrX T.i₀ (N + 1 + 1 - r))) :
        (Φ.mapC (LTheory.cone T.i₀)).X (N + 1 + 1 - r) ⟶ (Φ.mapC T.E).X (N + 1 + 1 - r)) := by
    rw [← J'.star_comp, Φ.inrX_coneComparison_f, Φ.map_star]; rfl
  have h₂ : J'.star ((Φ.coneComparison T.i₀).f (N + 1 + 1 - r)) ≫
      J'.star (inlX (Φ.mapH T.i₀) (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r)) =
      (Φ.F.map (J.star (inlX T.i₀ (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r))) :
        (Φ.mapC (LTheory.cone T.i₀)).X (N + 1 + 1 - r) ⟶ (Φ.mapC X₀.D).X (N + 1 - r)) := by
    rw [← J'.star_comp, Φ.inlX_coneComparison_f, Φ.map_star]; rfl
  have h4 : (Φ.F.map (P.φ.f (r - 1)) ≫ (LTheory.PairData.map Φ X₁).j.f (r - 1) ≫
        inlX (T.map Φ).i₁ (r - 1) r (down_rel_pred r)) ≫ (Φ.coneComparison T.i₁).f r =
      Φ.F.map (P.φ.f (r - 1)) ≫ Φ.F.map (X₁.j.f (r - 1)) ≫
        Φ.F.map (inlX T.i₁ (r - 1) r (down_rel_pred r)) := by
    erw [assoc]
    congr 1
    rw [LTheory.PairData.map_j, LTheory.TriadOn.map_i₁]
    erw [assoc]
    rw [Φ.inlX_coneComparison_f]
    rfl
  simp only [comp_f, dualHom_f, LTheory.InvFunctor.mapDual_f, Ψ, ΨF, comp_add, add_comp,
    Linear.comp_units_smul, Linear.units_smul_comp, assoc]
  erw [reassoc_of% h₁, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₂,
    Φ.inrX_coneComparison_f, Φ.inlX_coneComparison_f,
    map_top, LTheory.InvFunctor.relTop_mapRel, LTheory.InvFunctor.relTop_mapRel,
    h4]
  simp only [XIsoOfEq, eqToIso.hom]
  change Φ.F.map (J.star (inrX T.i₀ (N + 1 + 1 - r))) ≫ Φ.F.map (T.top r) ≫ Φ.F.map (inrX T.i₁ r) +
      Φ.F.map (J.star (inrX T.i₀ (N + 1 + 1 - r))) ≫
        J'.star (Φ.F.map (T.i₁.f (N + 1 + 1 - r))) ≫
          eqToHom (congrArg Φ.F.obj (congrArg X₁.D.X (by omega))) ≫
            Φ.F.map (LTheory.relTop X₁.δφ (r - 1)) ≫ Φ.F.map (inlX T.i₁ (r - 1) r (down_rel_pred r)) +
    ((r + 1).negOnePow •
        Φ.F.map (J.star (inlX T.i₀ (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r))) ≫
          Φ.F.map (LTheory.relTop X₀.δφ r) ≫ Φ.F.map (T.i₀.f r) ≫ Φ.F.map (inrX T.i₁ r) +
      r.negOnePow •
        Φ.F.map (J.star (inlX T.i₀ (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r))) ≫
          J'.star (Φ.F.map (X₀.j.f (N + 1 - r))) ≫
            eqToHom (congrArg Φ.F.obj (congrArg P.C.X (by omega))) ≫
              Φ.F.map (P.φ.f (r - 1)) ≫ Φ.F.map (X₁.j.f (r - 1)) ≫
                Φ.F.map (inlX T.i₁ (r - 1) r (down_rel_pred r))) =
    Φ.F.map (J.star (inrX T.i₀ (N + 1 + 1 - r)) ≫ T.top r ≫ inrX T.i₁ r +
      J.star (inrX T.i₀ (N + 1 + 1 - r)) ≫
        J.star (T.i₁.f (N + 1 + 1 - r)) ≫
          eqToHom (congrArg X₁.D.X (by omega)) ≫
            LTheory.relTop X₁.δφ (r - 1) ≫ inlX T.i₁ (r - 1) r (down_rel_pred r) +
      ((r + 1).negOnePow •
          J.star (inlX T.i₀ (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r)) ≫
            LTheory.relTop X₀.δφ r ≫ T.i₀.f r ≫ inrX T.i₁ r +
        r.negOnePow •
          J.star (inlX T.i₀ (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r)) ≫
            J.star (X₀.j.f (N + 1 - r)) ≫
              eqToHom (congrArg P.C.X (by omega)) ≫
                P.φ.f (r - 1) ≫ X₁.j.f (r - 1) ≫ inlX T.i₁ (r - 1) r (down_rel_pred r)))
  have heq1 : eqToHom (congrArg Φ.F.obj (congrArg X₁.D.X (show N + 1 + 1 - r = N + 1 - (r - 1) by omega))) =
      Φ.F.map (eqToHom (congrArg X₁.D.X (show N + 1 + 1 - r = N + 1 - (r - 1) by omega))) :=
    (eqToHom_map Φ.F _).symm
  have heq2 : eqToHom (congrArg Φ.F.obj (congrArg P.C.X (show N + 1 - r = N - (r - 1) by omega))) =
      Φ.F.map (eqToHom (congrArg P.C.X (show N + 1 - r = N - (r - 1) by omega))) :=
    (eqToHom_map Φ.F _).symm
  rw [← Φ.map_star, ← Φ.map_star, heq1, heq2]
  simp only [← Φ.F.map_comp, Units.smul_def, ← Φ.F.map_zsmul, ← Φ.F.map_add]

lemma map_isPoincareTop {T : LTheory.TriadOn X₀ X₁} (h : T.IsPoincareTop) : (T.map Φ).IsPoincareTop := by
  have h₀ := (h.map Φ.F).conjIso (Φ.mapDualIso (N + 1 + 1) (LTheory.cone T.i₀))
  rw [← Φ.dualHom_mapH, ← Φ.mapDual_eq, ← T.dualHom_coneComparison_comp_Ψ Φ] at h₀
  have h₁ := (h₀.conjIso (LTheory.dualIso J' (N + 1 + 1) (asIso (Φ.coneComparison T.i₀)))).conjIsoRight
    (asIso (Φ.coneComparison T.i₁)).symm
  have e₀ := Φ.coneComparison_comp_map_coneMap T.i₀
    (comm_of_kar X₀.pD_idem T.pE_idem T.i₀_kar)
  have e₁ := Φ.coneComparison_comp_map_coneMap T.i₁
    (comm_of_kar X₁.pD_idem T.pE_idem T.i₁_kar)
  rw [← cancel_mono (inv (Φ.coneComparison T.i₀)), assoc, assoc, IsIso.hom_inv_id, comp_id] at e₀
  rw [← cancel_mono (inv (Φ.coneComparison T.i₁)), assoc, assoc, IsIso.hom_inv_id, comp_id] at e₁
  have hs : (LTheory.dualIso J' (N + 1 + 1) (asIso (Φ.coneComparison T.i₀))).inv ≫
      Compression.dualHom J' (N + 1 + 1) (Φ.mapH T.coneIdem₀) ≫
        (LTheory.dualIso J' (N + 1 + 1) (asIso (Φ.coneComparison T.i₀))).hom =
      Compression.dualHom J' (N + 1 + 1) (T.map Φ).coneIdem₀ := by
    simp only [dualIso_inv, dualIso_hom, asIso_hom, asIso_inv, ← dualHom_comp, assoc, e₀]
  have ht : (asIso (Φ.coneComparison T.i₁)).symm.inv ≫ Φ.mapH T.coneIdem₁ ≫
      (asIso (Φ.coneComparison T.i₁)).symm.hom = (T.map Φ).coneIdem₁ := by
    simp only [Iso.symm_inv, Iso.symm_hom, asIso_hom, asIso_inv, e₁]
  have hf : ((LTheory.dualIso J' (N + 1 + 1) (asIso (Φ.coneComparison T.i₀))).inv ≫
      Compression.dualHom J' (N + 1 + 1) (Φ.coneComparison T.i₀) ≫ (T.map Φ).Ψ ≫ Φ.coneComparison T.i₁) ≫
        (asIso (Φ.coneComparison T.i₁)).symm.hom = (T.map Φ).Ψ := by
    simp only [dualIso_inv, asIso_inv, Iso.symm_hom, assoc, IsIso.hom_inv_id, comp_id]
    rw [← assoc, ← dualHom_comp, IsIso.hom_inv_id, dualHom_id, id_comp]
  rw [hs, ht, hf] at h₁
  exact h₁

theorem map_isPoincare {T : LTheory.TriadOn X₀ X₁} (h : T.IsPoincare) : (T.map Φ).IsPoincare :=
  ⟨LTheory.PairData.map_isPoincare Φ h.face₀, LTheory.PairData.map_isPoincare Φ h.face₁,
    map_isPoincareTop Φ h.top⟩

end TriadOn

end Map

private def PairOn.RelCobordant [HasBinaryBiproducts V] {P : LTheory.SymPoincare J N} (Y₀ Y₁ : LTheory.PairOn P) : Prop :=
  ∃ T : LTheory.TriadOn (LTheory.PairData.ofPairOn Y₀) (LTheory.PairData.ofPairOn Y₁), T.IsPoincareTop

namespace PairOn

variable [HasBinaryBiproducts V] {P : LTheory.SymPoincare J N}

lemma RelCobordant.refl (Y : LTheory.PairOn P) : Y.RelCobordant Y :=
  ⟨LTheory.TriadOn.cylinder _, LTheory.TriadOn.cylinder_isPoincareTop _⟩

lemma RelCobordant.symm {Y₀ Y₁ : LTheory.PairOn P} (h : Y₀.RelCobordant Y₁) : Y₁.RelCobordant Y₀ := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T.swap, LTheory.TriadOn.swap_isPoincareTop hT⟩

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.TriadOn.relCobordant {X₀ X₁ : LTheory.PairData P} {T : LTheory.TriadOn X₀ X₁}
    (h : T.IsPoincare) : (LTheory.TriadOn.pair₀ h).RelCobordant (LTheory.TriadOn.pair₁ h) :=
  ⟨T, h.top⟩

end PairOn

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.LiftingPair
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber LiftComplex

noncomputable section

namespace KaroubiFiltration

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ}

namespace QuotPoincare

variable (L : F.QuotPoincare (N + 1))

private abbrev toSymComplex : LTheory.SymComplex A.inv (N + 1) where
  C := L.C
  p := L.p
  p_idem := L.p_idem
  φ := L.φ
  φ_kar := L.φ_kar
  symm := L.symm

@[simp] lemma toSymComplex_C : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.QuotPoincare (N + 1)), L.toSymComplex.C = L.C := by intros; rfl
@[simp] lemma toSymComplex_p : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.QuotPoincare (N + 1)), L.toSymComplex.p = L.p := by intros; rfl
@[simp] lemma toSymComplex_φ : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.QuotPoincare (N + 1)), L.toSymComplex.φ = L.φ := by intros; rfl
private abbrev bdPair (Q : LTheory.SymPoincare F.sub.inv N)
    (e : LTheory.KarHtpyEquiv L.toSymComplex.bdP (Q.map F.inclI).p) : LTheory.SymPair A.inv N :=
  L.toSymComplex.bdTransport e (Q.map F.inclI).p_idem (Q.map F.inclI).support L.support

variable (Q : LTheory.SymPoincare F.sub.inv N) (e : LTheory.KarHtpyEquiv L.toSymComplex.bdP (Q.map F.inclI).p)

lemma bdPair_mem (r : ℤ) : F.U ((L.bdPair Q e).bd.C.X r) := (Q.C.X r).2

private def bdPairConj :
    Homotopy (Compression.dualHom F.quot.inv (N + 1) (F.projF.mapH L.φ) ≫
      ((L.bdPair Q e).toQuot F (L.bdPair_mem Q e)).φ ≫ F.projF.mapH L.φ)
      (N.negOnePow • F.projF.mapDual L.φ) := by
  let X := L.toSymComplex
  have HA : Homotopy (Compression.dualHom A.inv (N + 1) (X.bdTCone e) ≫ (L.bdPair Q e).Ψ)
      (LTheory.relDuality X.bdRel) := X.bdTRelHomotopy e
  have HC := ((F.projF.mapDualHomotopy HA).compLeft
    (Compression.dualHom F.quot.inv (N + 1) (F.projF.mapH X.coneπ))).compRight (F.projF.mapH L.φ)
  have k1 : inr (L.bdPair Q e).j ≫ X.bdTCone e ≫ X.coneπ = -L.φ := by
    rw [← assoc]
    erw [X.inr_comp_bdTCone e]
    rw [assoc, X.inr_comp_coneπ, comp_neg]
    exact congrArg Neg.neg X.dualHom_p_comp_φ
  have k2 : Compression.dualHom F.quot.inv (N + 1) (F.projF.mapH X.coneπ) ≫
      Compression.dualHom F.quot.inv (N + 1) (F.projF.mapH (X.bdTCone e)) ≫
        Compression.dualHom F.quot.inv (N + 1) (F.projF.mapH (inr (L.bdPair Q e).j)) =
      -Compression.dualHom F.quot.inv (N + 1) (F.projF.mapH L.φ) := by
    rw [← dualHom_comp, ← dualHom_comp, ← Functor.map_comp, ← Functor.map_comp, assoc, k1,
      Functor.map_neg, dualHom_neg]
  have k3 : X.p ≫ X.coneι ≫ X.coneπ = X.p := by rw [X.coneι_coneπ, comp_id]
  refine LTheory.homotopyCongr (HC.smul (-1 : ℤ)) ?_ ?_
  · rw [F.projF.mapDual_dualHom_comp, LTheory.SymPair.mapDual_Ψ_eq F (L.bdPair Q e) (L.bdPair_mem Q e)]
    erw [assoc, assoc, assoc, reassoc_of% k2]
    simp; rfl
  · rw [X.relDuality_bdRel, F.projF.mapDual_units_smul, Linear.comp_units_smul,
      Linear.units_smul_comp, assoc, ← F.projF.mapDual_comp, ← F.projF.mapDual_dualHom_comp,
      ← assoc, ← dualHom_comp, assoc, k3]
    rw [show Compression.dualHom A.inv (N + 1) X.p ≫ L.φ = L.φ from X.dualHom_p_comp_φ,
      Int.negOnePow_succ]
    simp [Units.smul_def]

lemma bdPair_f_kar :
    ((L.bdPair Q e).toQuot F (L.bdPair_mem Q e)).p ≫ F.projF.mapH L.φ ≫ L.toQuot.p =
      F.projF.mapH L.φ := by
  show F.projF.mapH (Compression.dualHom A.inv (N + 1) L.p) ≫ F.projF.mapH L.φ ≫ F.projF.mapH L.p = _
  rw [← Functor.map_comp, ← Functor.map_comp, L.φ_kar]

theorem bdPair_isometric (hN : N.negOnePow = 1) :
    Nonempty (LTheory.SymPoincare.HomotopyIsometry ((L.bdPair Q e).toQuot F (L.bdPair_mem Q e))
      L.toQuot) :=
  LTheory.SymPoincare.HomotopyIsometry.nonempty_of_conj (F.projF.mapH L.φ) (L.bdPair_f_kar Q e)
    (isKarEquiv_mapH_of_isPoincare L.poincare)
    (LTheory.homotopyCongr (L.bdPairConj Q e) rfl (by rw [hN, one_smul]))

theorem bdPair_isometric_neg (hN : N.negOnePow = -1) :
    Nonempty (LTheory.SymPoincare.HomotopyIsometry ((L.bdPair Q e).toQuot F (L.bdPair_mem Q e))
      L.toQuot.neg) :=
  LTheory.SymPoincare.HomotopyIsometry.nonempty_of_conj (F.projF.mapH L.φ) (L.bdPair_f_kar Q e)
    (isKarEquiv_mapH_of_isPoincare L.poincare)
    (LTheory.homotopyCongr (L.bdPairConj Q e) rfl (by rw [hN, Units.neg_smul, one_smul]))

lemma bdPair_bd : (L.bdPair Q e).bd = L.toSymComplex.bdTBd e (Q.map F.inclI).p_idem
    (Q.map F.inclI).support := rfl

theorem exists_bdPair_isometric (Q : LTheory.SymPoincare F.sub.inv N)
    (e : LTheory.KarHtpyEquiv L.toSymComplex.bdP (Q.map F.inclI).p) :
    ∃ (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)),
      Nonempty (LTheory.SymPoincare.HomotopyIsometry (X.toQuot F hU)
        (if N.negOnePow = 1 then L.toQuot else L.toQuot.neg)) := by
  refine ⟨L.bdPair Q e, L.bdPair_mem Q e, ?_⟩
  split_ifs with hN
  · exact L.bdPair_isometric Q e hN
  · exact L.bdPair_isometric_neg Q e ((Int.units_eq_one_or _).resolve_left hN)

variable (h : LTheory.SupportedIn L.p 1 (N + 1))

theorem exists_subBoundary : ∃ Q : LTheory.SymPoincare F.sub.inv N,
    Nonempty (LTheory.SymPoincare.HomotopyIsometry (L.toSymComplex.boundary h) (Q.map F.inclI)) :=
  L.toSymComplex.exists_sub_boundary h L.poincare

private def subBd : LTheory.SymPoincare F.sub.inv N := (L.exists_subBoundary h).choose

private def subBdIso :
    LTheory.SymPoincare.HomotopyIsometry (L.toSymComplex.boundary h) ((L.subBd h).map F.inclI) :=
  (L.exists_subBoundary h).choose_spec.some

private abbrev liftPair : LTheory.SymPair A.inv N := L.bdPair (L.subBd h) (L.subBdIso h).toKarHtpyEquiv

end QuotPoincare

variable (F) in

protected structure LiftingPair (D' : LTheory.SymPoincare F.quot.inv (N + 1)) where
  
  X : LTheory.SymPair A.inv N
  
  mem : ∀ r, F.U (X.bd.C.X r)
  
  iso : LTheory.SymPoincare.HomotopyIsometry (X.toQuot F mem) D'

namespace LiftingPair

variable {D' D'' : LTheory.SymPoincare F.quot.inv (N + 1)} (P : F.LiftingPair D')

protected abbrev bd : LTheory.SymPoincare F.sub.inv N := P.X.bdLift F P.mem

@[simp]
lemma map_incl_bd : P.bd.map F.incl = P.X.bd := rfl

protected abbrev bdCls : LTheory.Lconc F.sub N := LTheory.Lconc.cls P.bd

private def ofIsometry (e : LTheory.SymPoincare.HomotopyIsometry D' D'') : F.LiftingPair D'' where
  X := P.X
  mem := P.mem
  iso := P.iso.trans e

@[simp] lemma ofIsometry_X : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {D' D'' : HSFormal.LTheory.SymPoincare F.quot.inv (N + 1)} (P : F.LiftingPair D') (e : D'.HomotopyIsometry D''), (P.ofIsometry e).X = P.X := by intros; rfl
@[simp] lemma ofIsometry_iso : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {D' D'' : HSFormal.LTheory.SymPoincare F.quot.inv (N + 1)} (P : F.LiftingPair D') (e : D'.HomotopyIsometry D''), (P.ofIsometry e).iso = P.iso.trans e := by intros; rfl
@[simp]
lemma ofIsometry_bd (e : LTheory.SymPoincare.HomotopyIsometry D' D'') : (P.ofIsometry e).bd = P.bd := rfl

end LiftingPair

theorem nonempty_liftingPair (D' : LTheory.SymPoincare F.quot.inv (N + 1))
    (hp : ∀ r, 1 ≤ r → r ≤ N + 1 → D'.p.f r = 𝟙 _) (hs : LTheory.SupportedIn D'.p 1 (N + 1)) :
    Nonempty (F.LiftingPair D') := by
  rcases Int.units_eq_one_or N.negOnePow with hN | hN
  · obtain ⟨L, hL, -, ⟨eL⟩⟩ := exists_quotPoincare_of_supportedIn 1 zero_le_one D' hp hs
    obtain ⟨e₁⟩ := L.bdPair_isometric _ (L.subBdIso hL).toKarHtpyEquiv hN
    exact ⟨⟨L.liftPair hL, L.bdPair_mem _ _, e₁.trans eL⟩⟩
  · obtain ⟨L, hL, -, ⟨eL⟩⟩ := exists_quotPoincare_of_supportedIn 1 zero_le_one D'.neg hp hs
    obtain ⟨e₁⟩ := L.bdPair_isometric_neg _ (L.subBdIso hL).toKarHtpyEquiv hN
    have e₂ := eL.neg
    rw [LTheory.SymPoincare.neg_neg] at e₂
    exact ⟨⟨L.liftPair hL, L.bdPair_mem _ _, e₁.trans e₂⟩⟩

theorem exists_lift_with_subModel (D'' : LTheory.SymPoincare F.quot.inv (N + 1)) (hN : 0 ≤ N)
    (hp : ∀ r, 0 ≤ r → r ≤ N + 1 → D''.p.f r = 𝟙 _) (hs : LTheory.SupportedIn D''.p 0 (N + 1)) :
    ∃ (L : F.QuotPoincare (N + 1)) (Q : LTheory.SymPoincare F.sub.inv N)
      (_ : LTheory.KarHtpyEquiv L.toSymComplex.bdP (Q.map F.inclI).p),
      Nonempty (LTheory.SymPoincare.HomotopyIsometry L.toQuot D'') := by
  obtain ⟨L, -, hL1, ⟨eL⟩⟩ := exists_quotPoincare_of_supportedIn 0 le_rfl D'' hp hs
  obtain ⟨L', a, b, hab, ⟨e'⟩⟩ := KaroubiFiltration.QuotPoincare.exists_flat L (by omega) (hL1 0 le_rfl (by omega))
  obtain ⟨q, hq, hsq, ⟨eq⟩⟩ := L'.toSymComplex.exists_trunc a b L'.support hab
  obtain ⟨Q, ⟨eQ⟩⟩ := L'.toSymComplex.exists_sub_of_trunc L'.poincare eq hq hsq
  exact ⟨L', Q, eQ, ⟨e'.trans eL⟩⟩

theorem nonempty_liftingPair_of_free (D' : LTheory.SymPoincare F.quot.inv (N + 1)) (hN : 0 ≤ N)
    (hp : ∀ r, 0 ≤ r → r ≤ N + 1 → D'.p.f r = 𝟙 _) (hs : LTheory.SupportedIn D'.p 0 (N + 1)) :
    Nonempty (F.LiftingPair D') := by
  rcases Int.units_eq_one_or N.negOnePow with hN' | hN'
  · obtain ⟨L, Q, e, ⟨eL⟩⟩ := exists_lift_with_subModel D' hN hp hs
    obtain ⟨e₁⟩ := L.bdPair_isometric Q e hN'
    exact ⟨⟨L.bdPair Q e, L.bdPair_mem Q e, e₁.trans eL⟩⟩
  · obtain ⟨L, Q, e, ⟨eL⟩⟩ := exists_lift_with_subModel D'.neg hN hp hs
    obtain ⟨e₁⟩ := L.bdPair_isometric_neg Q e hN'
    have e₂ := eL.neg
    rw [LTheory.SymPoincare.neg_neg] at e₂
    exact ⟨⟨L.bdPair Q e, L.bdPair_mem Q e, e₁.trans e₂⟩⟩

theorem nonempty_liftingPair_of_isometric_free {D' D'' : LTheory.SymPoincare F.quot.inv (N + 1)}
    (hN : 0 ≤ N) (hp : ∀ r, 0 ≤ r → r ≤ N + 1 → D''.p.f r = 𝟙 _)
    (hs : LTheory.SupportedIn D''.p 0 (N + 1)) (e : LTheory.SymPoincare.Isometric D'' D') :
    Nonempty (F.LiftingPair D') :=
  let ⟨P⟩ := nonempty_liftingPair_of_free D'' hN hp hs
  let ⟨e⟩ := e
  ⟨P.ofIsometry e⟩

theorem nonempty_liftingPair_of_isometric {D' D'' : LTheory.SymPoincare F.quot.inv (N + 1)}
    (hp : ∀ r, 1 ≤ r → r ≤ N + 1 → D''.p.f r = 𝟙 _) (hs : LTheory.SupportedIn D''.p 1 (N + 1))
    (e : LTheory.SymPoincare.Isometric D'' D') : Nonempty (F.LiftingPair D') :=
  let ⟨P⟩ := nonempty_liftingPair D'' hp hs
  let ⟨e⟩ := e
  ⟨P.ofIsometry e⟩

end KaroubiFiltration

namespace SymPair

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

private def liftingPair (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    F.LiftingPair (X.toQuot F hU) where
  X := X
  mem := hU
  iso := .refl _

@[simp] lemma liftingPair_X : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) {N : ℤ} (X : HSFormal.LTheory.SymPair A.inv N) (hU : ∀ (r : ℤ), F.U (X.bd.C.X r)), (HSFormal.LTheory.SymPair.liftingPair F X hU).X = X := by intros; rfl
@[simp] lemma liftingPair_iso : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) {N : ℤ} (X : HSFormal.LTheory.SymPair A.inv N) (hU : ∀ (r : ℤ), F.U (X.bd.C.X r)), (HSFormal.LTheory.SymPair.liftingPair F X hU).iso = HSFormal.LTheory.SymPoincare.HomotopyIsometry.refl (HSFormal.LTheory.SymPair.toQuot F X hU) := by intros; rfl
@[simp]
lemma liftingPair_bd (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    (X.liftingPair F hU).bd = X.bdLift F hU := rfl

lemma liftingPair_bdCls (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    (X.liftingPair F hU).bdCls = LTheory.Lconc.cls (X.bdLift F hU) := rfl

end SymPair

namespace KaroubiFiltration.LiftingPair

variable {A B : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B} {N : ℤ}
  {D' : LTheory.SymPoincare F.quot.inv (N + 1)} (P : F.LiftingPair D') (Φ : LTheory.FiltrationHom F F')

protected def map : F'.LiftingPair (D'.map Φ.quot) where
  X := P.X.map Φ.toHom
  mem r := Φ.map_mem _ (P.mem r)
  iso := (LTheory.SymPoincare.HomotopyIsometry.ofEq'
    (P.X.toQuot_map F P.mem Φ fun r ↦ Φ.map_mem _ (P.mem r)).symm).trans (P.iso.map Φ.quot)

@[simp]
lemma map_X : (P.map Φ).X = P.X.map Φ.toHom := rfl

@[simp]
lemma map_bd : (P.map Φ).bd = P.bd.map Φ.sub := rfl

lemma map_bdCls : (P.map Φ).bdCls = LTheory.Lconc.map Φ.sub P.bdCls := by
  rw [LTheory.Lconc.map_cls]; rfl

end KaroubiFiltration.LiftingPair

namespace SymPair

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

lemma toQuot_neg (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    X.neg.toQuot F hU = (X.toQuot F hU).neg := by
  have ht (r : ℤ) : X.neg.top r = -X.top r := by simp [LTheory.SymPair.top, LTheory.relTop]
  refine LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq ?_)
  ext r
  rw [LTheory.SymPoincare.neg_φ, neg_f_apply, toClosed_φ_f, toClosed_φ_f, ht, Functor.map_neg]; rfl

lemma bdLift_neg (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    X.neg.bdLift F hU = (X.bdLift F hU).neg := by
  refine LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq ?_)
  ext r
  rfl

end SymPair

namespace KaroubiFiltration.LiftingPair

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} {D' : LTheory.SymPoincare F.quot.inv (N + 1)}
  (P : F.LiftingPair D')

protected def neg : F.LiftingPair D'.neg where
  X := P.X.neg
  mem := P.mem
  iso := (LTheory.SymPoincare.HomotopyIsometry.ofEq' (P.X.toQuot_neg F P.mem)).trans P.iso.neg

lemma neg_bd : P.neg.bd = P.bd.neg := P.X.bdLift_neg F P.mem

lemma neg_bdCls : P.neg.bdCls = -P.bdCls := by
  rw [LiftingPair.bdCls, neg_bd, LTheory.Lconc.cls_neg]

end KaroubiFiltration.LiftingPair

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.BoundaryConstructionRel
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression BoundaryConstruction

noncomputable section

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V] {J : Compression.StrictInvolution V}
  {N : ℤ} {P : LTheory.SymPoincare J N} {W : LTheory.PairData P}

section ConeStarD

variable {A B : ChainComplex V ℤ} (f : A ⟶ B)

lemma bcrel_star_fstX_star_d (i i' k : ℤ) (hi : (ComplexShape.down ℤ).Rel i i')
    (hk : (ComplexShape.down ℤ).Rel i' k) :
    J.star (fstX f i' k hk) ≫ J.star (homotopyCofiber.d f i i') =
      -J.star (A.d i' k) ≫ J.star (fstX f i i' hi) :=
  LTheory.cone.star_fstX_d f i i' k hi hk

lemma bcrel_star_fstX_star_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {A B : ChainComplex.{_lu1, _lu0, 0} V ℤ} (f : Quiver.Hom.{_lu1, max _lu0 _lu1} A B) (i i' k : ℤ) (hi : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i i') (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i' k) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.X.{_lu1, _lu0, 0} f i) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} f i' k hk)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.d.{_lu1, _lu0, 0} f i i')) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (Neg.neg.{_lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} A i' k)) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} f i i' hi)))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.bcrel_star_fstX_star_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma bcrel_star_sndX_star_d (i i' : ℤ) (hi : (ComplexShape.down ℤ).Rel i i') :
    J.star (sndX f i') ≫ J.star (homotopyCofiber.d f i i') =
      J.star (f.f i') ≫ J.star (fstX f i i' hi) + J.star (B.d i i') ≫ J.star (sndX f i) :=
  LTheory.cone.star_sndX_d f i i' hi

lemma bcrel_star_sndX_star_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {A B : ChainComplex.{_lu1, _lu0, 0} V ℤ} (f : Quiver.Hom.{_lu1, max _lu0 _lu1} A B) (i i' : ℤ) (hi : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i i') {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.X.{_lu1, _lu0, 0} f i) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} f i')) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.d.{_lu1, _lu0, 0} f i i')) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HAdd.hAdd.{_lu1, _lu1, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} f i')) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} f i i' hi))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} B i i')) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} f i)))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.bcrel_star_sndX_star_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_star_inlX_of_eq {i k k' : ℤ} (h : (ComplexShape.down ℤ).Rel i k)
    (h' : (ComplexShape.down ℤ).Rel i k') :
    J.star (fstX f i k h) ≫ J.star (inlX f k' i h') =
      (A.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h h'; omega)).hom :=
  LTheory.cone.star_fstX_inlX' f h h'

lemma star_fstX_star_inlX_of_eq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {A B : ChainComplex.{_lu1, _lu0, 0} V ℤ} (f : Quiver.Hom.{_lu1, max _lu0 _lu1} A B) {i k k' : ℤ} (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) (h' : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} A k') Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} f i k h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} f k' i h')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} A (Decidable.byContradiction fun (a : ¬Eq.{1} k k') => HSFormal.LTheory.star_fstX_star_inlX_of_eq._proof_1 (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i k) h) (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i k') h') a))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_fstX_star_inlX_of_eq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_eq {i k k' : ℤ} (h : (ComplexShape.down ℤ).Rel i k)
    (h' : (ComplexShape.down ℤ).Rel i k') :
    J.star (fstX f i k' h') = (A.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h h'; omega :
      k' = k)).hom ≫ J.star (fstX f i k h) := by
  obtain rfl : k' = k := by simp only [ComplexShape.down_Rel] at h h'; omega
  simp

end ConeStarD

section ConeMapStar

variable {B D B' D' : ChainComplex V ℤ} {j : B ⟶ D} {j' : B' ⟶ D'} {m : B ⟶ B'} {n : D ⟶ D'}
  (hmn : m ≫ j' = j ≫ n)

@[simp]
lemma star_coneMap_f_star_inrX (i : ℤ) :
    J.star ((LTheory.coneMap m n hmn).f i) ≫ J.star (inrX j i) = J.star (inrX j' i) ≫ J.star (n.f i) := by
  rw [← J.star_comp, ← J.star_comp, inrX_coneMap_f]

@[simp] lemma star_coneMap_f_star_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {B D B' D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {j : Quiver.Hom.{_lu1, max _lu0 _lu1} B D} {j' : Quiver.Hom.{_lu1, max _lu0 _lu1} B' D'} {m : Quiver.Hom.{_lu1, max _lu0 _lu1} B B'} {n : Quiver.Hom.{_lu1, max _lu0 _lu1} D D'} (hmn : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} m j') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} j n)) (i : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} D i) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.coneMap.{_lu1, _lu0} m n hmn) i)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} j i)) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} j' i)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} n i)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_coneMap_f_star_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_coneMap_f_star_inlX (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    J.star ((LTheory.coneMap m n hmn).f i) ≫ J.star (inlX j k i hk) =
      J.star (inlX j' k i hk) ≫ J.star (m.f k) := by
  rw [← J.star_comp, ← J.star_comp, inlX_coneMap_f]
@[simp] lemma star_coneMap_f_star_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {B D B' D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {j : Quiver.Hom.{_lu1, max _lu0 _lu1} B D} {j' : Quiver.Hom.{_lu1, max _lu0 _lu1} B' D'} {m : Quiver.Hom.{_lu1, max _lu0 _lu1} B B'} {n : Quiver.Hom.{_lu1, max _lu0 _lu1} D D'} (hmn : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} m j') (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} j n)) (i k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} B k) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.coneMap.{_lu1, _lu0} m n hmn) i)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} j k i hk)) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} j' k i hk)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} m k)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_coneMap_f_star_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end ConeMapStar

section HTopComm

variable {D : ChainComplex V ℤ} {M : ℤ} {f : Compression.dualComplex J M D ⟶ D}

omit [HasBinaryBiproducts V] in

lemma hTop_hom_comm (H : Homotopy f 0) (i : ℤ) : f.f i =
    i.negOnePow • J.star (D.d (M - i + 1) (M - i)) ≫
      (D.XIsoOfEq (by omega : M - i + 1 = M + 1 - i)).hom ≫ hTop H i +
    (D.XIsoOfEq (by omega : M - i = M + 1 - (i + 1))).hom ≫ hTop H (i + 1) ≫ D.d (i + 1) i := by
  have h := H.comm i
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp), zero_f, add_zero] at h
  rw [h, hTop_eq H (i - 1) i (by omega), hTop_eq H i (i + 1) rfl]
  simp only [dualComplex_d, Linear.units_smul_comp, assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc,
    XIsoOfEq_rfl, Iso.refl_hom, id_comp]
  rw [star_d_XIsoOfEq_assoc D (M - i) (by omega : M - i + 1 = M - (i - 1))]

end HTopComm

section GenericKar

lemma cone_ext_to_star {B D : ChainComplex V ℤ} (j : B ⟶ D) {A : V} (i k : ℤ)
    (h : (ComplexShape.down ℤ).Rel i k) {f g : A ⟶ (LTheory.cone j).X i}
    (h₁ : f ≫ J.star (inlX j k i h) = g ≫ J.star (inlX j k i h))
    (h₂ : f ≫ J.star (inrX j i) = g ≫ J.star (inrX j i)) : f = g := by
  have e : 𝟙 ((LTheory.cone j).X i) = J.star (inlX j k i h) ≫ J.star (fstX j i k h) +
      J.star (inrX j i) ≫ J.star (sndX j i) := by
    rw [← J.star_comp, ← J.star_comp, ← J.star_add, ← LTheory.cone.id_X j i k h]
    simp
  rw [← comp_id f, ← comp_id g, e]
  simp only [comp_add, ← assoc, h₁, h₂]

variable {K M Q : ChainComplex V ℤ} {eK : K ⟶ K} {eM : M ⟶ M} {eQ : Q ⟶ Q} {i : K ⟶ M}
  {q : M ⟶ Q}

omit [HasBinaryBiproducts V] in

protected def KarSplit.ofDegreewise (S : LTheory.DegreewiseSplit i q) (heK : eK ≫ eK = eK) (heM : eM ≫ eM = eM)
    (heQ : eQ ≫ eQ = eQ) (hi : eK ≫ i = i ≫ eM) (hq : eM ≫ q = q ≫ eQ) :
    LTheory.KarSplit eK eM eQ i q where
  t n := eM.f n ≫ S.t n ≫ eK.f n
  s n := eQ.f n ≫ S.s n ≫ eM.f n
  t_kar n := by simp only [← assoc, idem_f heM]; simp only [assoc, idem_f heK]
  s_kar n := by simp only [← assoc, idem_f heQ]; simp only [assoc, idem_f heM]
  it n := by
    have h : i.f n ≫ eM.f n = eK.f n ≫ i.f n := by rw [← comp_f, ← comp_f, hi]
    rw [reassoc_of% h, S.it_assoc, idem_f heK]
  sq n := by
    have h : eM.f n ≫ q.f n = q.f n ≫ eQ.f n := by rw [← comp_f, ← comp_f, hq]
    rw [assoc, assoc, h, S.sq_assoc, idem_f heQ]
  total n := by
    have h₁ : i.f n ≫ eM.f n = eK.f n ≫ i.f n := by rw [← comp_f, ← comp_f, hi]
    have h₂ : eM.f n ≫ q.f n = q.f n ≫ eQ.f n := by rw [← comp_f, ← comp_f, hq]
    have e : eM.f n ≫ (S.t n ≫ i.f n + q.f n ≫ S.s n) ≫ eM.f n = eM.f n := by
      rw [S.total, id_comp, idem_f heM]
    simp only [comp_add, add_comp, assoc] at e ⊢
    rw [← h₁, ← reassoc_of% h₂]
    exact e

protected def desuspConeKarSplit {B D : ChainComplex V ℤ} (j : B ⟶ D) {pB : B ⟶ B} {pD : D ⟶ D}
    (hB : pB ≫ pB = pB) (hD : pD ≫ pD = pD) (h : pB ≫ j = j ≫ pD) :
    LTheory.KarSplit (LTheory.desuspMap pD) (LTheory.desuspMap (LTheory.coneMap pB pD h)) pB (LTheory.desuspMap (inr j)) (LTheory.coneFst j) :=
  LTheory.KarSplit.ofDegreewise (LTheory.coneSplit j) (by rw [← desuspMap_comp, hD])
    (by rw [← desuspMap_comp, coneMap_idem _ hB hD]) hB
    (by rw [← desuspMap_comp, ← desuspMap_comp]; congr 1; ext n; simp)
    (by ext n; simp)

omit [HasBinaryBiproducts V] in
lemma IsKarEquiv.desuspMap' {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} {f : X ⟶ Y}
    (h : LTheory.IsKarEquiv e e' f) : LTheory.IsKarEquiv (LTheory.desuspMap e) (LTheory.desuspMap e') (LTheory.desuspMap f) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨LTheory.desuspMap g, by rw [← desuspMap_comp, ← desuspMap_comp, hg],
    ⟨LTheory.homotopyCongr (LTheory.desuspHomotopy H₁) rfl rfl⟩, ⟨LTheory.homotopyCongr (LTheory.desuspHomotopy H₂) rfl rfl⟩⟩

section DesuspCone

variable {B D : ChainComplex V ℤ} (j : B ⟶ D) {pB : B ⟶ B} {pD : D ⟶ D} (h : pB ≫ j = j ≫ pD)

lemma desuspMap_inr_comm :
    LTheory.desuspMap pD ≫ LTheory.desuspMap (inr j) = LTheory.desuspMap (inr j) ≫ LTheory.desuspMap (LTheory.coneMap pB pD h) := by
  rw [← desuspMap_comp, ← desuspMap_comp]; congr 1; ext n; simp

lemma coneFst_comm : LTheory.desuspMap (LTheory.coneMap pB pD h) ≫ LTheory.coneFst j = LTheory.coneFst j ≫ pB := by
  ext n; simp
end DesuspCone

end GenericKar

namespace TriadOn

variable (T : LTheory.TriadOn W (LTheory.PairData.zero P))

omit [HasBinaryBiproducts V] in
lemma i₁_eq_zero : T.i₁ = 0 := by
  have h := T.i₁_kar
  simp only [LTheory.PairData.zero_pD, zero_comp] at h
  exact h.symm

omit [HasBinaryBiproducts V] in
@[simp]
lemma j_comp_i₀ : W.j ≫ T.i₀ = 0 := by
  have h := T.comm
  simpa using h

omit [HasBinaryBiproducts V] in
@[simp]
lemma j_f_comp_i₀_f (r : ℤ) : W.j.f r ≫ T.i₀.f r = 0 := by
  rw [← comp_f, T.j_comp_i₀, zero_f]

@[simp] lemma j_f_comp_i₀_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) r) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.PairData.j.{_lu1, _lu0} W) r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu1, _lu0} T) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.j_f_comp_i₀_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected def coneSnd : LTheory.cone T.i₁ ⟶ T.E :=
  desc T.i₁ (𝟙 T.E) (Homotopy.ofEq (by rw [comp_id]; exact T.i₁_eq_zero))

@[simp]
lemma inrX_coneSnd_f (r : ℤ) : inrX T.i₁ r ≫ T.coneSnd.f r = 𝟙 _ := by
  simp [TriadOn.coneSnd]

@[simp] lemma inrX_coneSnd_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) r) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu1, _lu0} T) r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.coneSnd.{_lu0, _lu1} T) r) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.inrX_coneSnd_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inlX_coneSnd_f (r k : ℤ) (h : (ComplexShape.down ℤ).Rel k r) :
    inlX T.i₁ r k h ≫ T.coneSnd.f k = 0 := by
  simp [TriadOn.coneSnd, Homotopy.ofEq]

@[simp] lemma inlX_coneSnd_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (r k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k r) {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) k) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₁.{_lu1, _lu0} T) r k h) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.coneSnd.{_lu0, _lu1} T) k) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.inlX_coneSnd_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private def Ψ₀ : Compression.dualComplex J (N + 1 + 1) (LTheory.cone T.i₀) ⟶ T.E := T.Ψ ≫ T.coneSnd

lemma Ψ₀_f (r : ℤ) : T.Ψ₀.f r = J.star (inrX T.i₀ (N + 1 + 1 - r)) ≫ T.top r +
    (r + 1).negOnePow • J.star (inlX T.i₀ (N + 1 - r) (N + 1 + 1 - r) (down_rel_sub (N + 1) r)) ≫
      LTheory.relTop W.δφ r ≫ T.i₀.f r := by
  simp [Ψ₀, ΨF]

protected def Φ : Compression.dualComplex J (N + 1 + 1) T.E ⟶ LTheory.cone T.i₀ := LTheory.transposeHom J (N + 1 + 1) T.Ψ₀

@[simp]
lemma Φ_f_sndX (r : ℤ) : T.Φ.f r ≫ sndX T.i₀ r = T.top r := by
  rw [TriadOn.Φ, transposeHom_f, Linear.units_smul_comp, assoc,
    eqToHom_sndX (sub_sub_cancel (N + 1 + 1) r), Ψ₀_f]
  simp only [J.star_add, J.star_comp, J.star_star, J.star_units_smul, add_comp, assoc,
    inrX_sndX_assoc, Linear.units_smul_comp, inlX_sndX_assoc, zero_comp, comp_zero, smul_zero,
    add_zero]
  exact hTop_transpose T.δφ T.symm r

@[simp]
lemma Φ_f_fstX (r : ℤ) : T.Φ.f r ≫ fstX T.i₀ r (r - 1) (down_rel_pred r) =
    -(J.star (T.i₀.f (N + 1 + 1 - r)) ≫
      (W.D.XIsoOfEq (by omega : N + 1 + 1 - r = N + 1 - (r - 1))).hom ≫ LTheory.relTop W.δφ (r - 1)) := by
  rw [TriadOn.Φ, transposeHom_f, Linear.units_smul_comp, assoc,
    eqToHom_fstX (sub_sub_cancel (N + 1 + 1) r) _ (down_rel_sub (N + 1) (N + 1 + 1 - r)), Ψ₀_f]
  simp only [J.star_add, J.star_comp, J.star_star, J.star_units_smul, add_comp, assoc,
    inrX_fstX_assoc, Linear.units_smul_comp, inlX_fstX_assoc, zero_comp, comp_zero, zero_add]
  rw [relTop_eq_hTop, star_hTop W.δφ W.symm (N + 1 + 1 - r) (r - 1) (by omega)]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, assoc]
  simp only [XIsoOfEq, eqToIso.hom, eqToHom_trans, eqToHom_refl, comp_id]
  conv_rhs => rw [← one_smul ℤˣ (J.star _ ≫ _), ← Units.neg_smul]
  congr 1
  (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)

@[simp]
lemma Φ_f_fstX' (r k : ℤ) (h : (ComplexShape.down ℤ).Rel r k) : T.Φ.f r ≫ fstX T.i₀ r k h =
    -(J.star (T.i₀.f (N + 1 + 1 - r)) ≫
      (W.D.XIsoOfEq (by simp at h; omega : N + 1 + 1 - r = N + 1 - k)).hom ≫ LTheory.relTop W.δφ k) := by
  obtain rfl : k = r - 1 := by simp at h; omega
  exact T.Φ_f_fstX r

lemma star_fstX_star_Φ_f (r k : ℤ) (h : (ComplexShape.down ℤ).Rel r k) :
    J.star (fstX T.i₀ r k h) ≫ J.star (T.Φ.f r) =
      -(J.star (LTheory.relTop W.δφ k) ≫ (W.D.XIsoOfEq (by simp at h; omega : N + 1 - k =
        N + 1 + 1 - r)).hom ≫ T.i₀.f (N + 1 + 1 - r)) := by
  rw [← J.star_comp, Φ_f_fstX']
  simp [J.star_comp]

lemma star_fstX_star_Φ_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (r k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) r k) {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu1, _lu0} T) r k h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T) r)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (Neg.neg.{_lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HSFormal.LTheory.relTop.{_lu1, _lu0} (HSFormal.LTheory.PairData.δφ.{_lu1, _lu0} W) k)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HSFormal.LTheory.PairData.D.{_lu1, _lu0} W) (Decidable.byContradiction fun (a : ¬Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) k) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r)) => HSFormal.LTheory.TriadOn.star_fstX_star_Φ_f._proof_1 r k (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ r k) h) a))) (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu1, _lu0} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r))))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_fstX_star_Φ_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_star_Φ_f (r : ℤ) : J.star (sndX T.i₀ r) ≫ J.star (T.Φ.f r) = J.star (T.top r) := by
  rw [← J.star_comp, Φ_f_sndX]

lemma star_sndX_star_Φ_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) r)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu1, _lu0} T) r)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T) r)) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HSFormal.LTheory.TriadOn.top.{_lu1, _lu0} T r)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_sndX_star_Φ_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma Φ_f (r : ℤ) : T.Φ.f r = T.top r ≫ inrX T.i₀ r -
    (J.star (T.i₀.f (N + 1 + 1 - r)) ≫
      (W.D.XIsoOfEq (by omega : N + 1 + 1 - r = N + 1 - (r - 1))).hom ≫ LTheory.relTop W.δφ (r - 1)) ≫
        inlX T.i₀ (r - 1) r (down_rel_pred r) := by
  apply ext_to_X T.i₀ r (r - 1) (down_rel_pred r) <;> simp

lemma Ψ₀_kar : Compression.dualHom J (N + 1 + 1) T.coneIdem₀ ≫ T.Ψ₀ ≫ T.pE = T.Ψ₀ := by
  have h : T.coneIdem₁ ≫ T.coneSnd = T.coneSnd ≫ T.pE := by
    ext n
    apply ext_from_X T.i₁ (n - 1) n (down_rel_pred n) <;> simp
  have hΨ := T.Ψ_kar
  rw [Ψ₀, assoc, ← h, ← assoc T.Ψ, ← assoc, hΨ]

lemma Φ_kar : Compression.dualHom J (N + 1 + 1) T.pE ≫ T.Φ ≫ T.coneIdem₀ = T.Φ :=
  transposeHom_kar T.Ψ₀_kar

lemma Φ_comm : Compression.dualHom J (N + 1 + 1) T.pE ≫ T.Φ = T.Φ ≫ T.coneIdem₀ :=
  comm_of_kar (dualHom_idem T.pE_idem) (coneMap_idem _ W.pD_idem T.pE_idem) T.Φ_kar

protected abbrev ZD : ChainComplex V ℤ := LTheory.desusp (LTheory.cone T.Φ)

protected abbrev pZ : T.ZD ⟶ T.ZD := LTheory.desuspMap (LTheory.coneMap (Compression.dualHom J (N + 1 + 1) T.pE) T.coneIdem₀ T.Φ_comm)

lemma pZ_idem : T.pZ ≫ T.pZ = T.pZ := by
  rw [← desuspMap_comp, coneMap_idem _ (dualHom_idem T.pE_idem)
    (coneMap_idem _ W.pD_idem T.pE_idem)]

private def jZ : P.C ⟶ T.ZD where
  f r := W.j.f r ≫ inlX T.i₀ r (r + 1) (down_rel_succ r) ≫ inrX T.Φ (r + 1)
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp at h; omega
    simp [inlX_d_assoc T.i₀ (r' + 1 + 1) (r' + 1) r' (down_rel_succ _) (down_rel_succ _)]

@[simp]
lemma jZ_f (r : ℤ) : (T.jZ).f r = W.j.f r ≫ inlX T.i₀ r (r + 1) (down_rel_succ r) ≫
    inrX T.Φ (r + 1) := rfl

private abbrev τ (N k : ℤ) : ℤˣ := (k + (k + 1) * (N - k)).negOnePow

protected def R (s k : ℤ) (h : s + k = N + 1) : T.ZD.X s ⟶ T.ZD.X k :=
  (k + 1).negOnePow • (J.star (inrX T.Φ (s + 1)) ≫ J.star (inrX T.i₀ (s + 1)) ≫
      (T.E.XIsoOfEq (by omega : s + 1 = N + 1 + 1 - k)).hom ≫
        inlX T.Φ k (k + 1) (down_rel_succ k)) +
    J.star (inrX T.Φ (s + 1)) ≫ J.star (inlX T.i₀ s (s + 1) (down_rel_succ s)) ≫
      (W.D.XIsoOfEq (by omega : s = N + 1 - k)).hom ≫ LTheory.relTop W.δφ k ≫
        inlX T.i₀ k (k + 1) (down_rel_succ k) ≫ inrX T.Φ (k + 1) +
    τ N k • (J.star (inlX T.Φ s (s + 1) (down_rel_succ s)) ≫
      (T.E.XIsoOfEq (by omega : N + 1 + 1 - s = k + 1)).hom ≫ inrX T.i₀ (k + 1) ≫
        inrX T.Φ (k + 1))

set_option maxHeartbeats 400000 in

lemma R_comm (i : ℤ) : (Compression.dualHom J N T.jZ ≫ P.φ ≫ T.jZ).f i =
    ((Compression.dualComplex J N T.ZD).d i (i - 1) ≫ T.R (N - (i - 1)) i (by omega) :
      T.ZD.X (N - i) ⟶ T.ZD.X i) + T.R (N - i) (i + 1) (by omega) ≫ T.ZD.d (i + 1) i := by
  have hs : (ComplexShape.down ℤ).Rel (N - (i - 1) + 1) (N - i + 1) := by simp; omega
  apply LTheory.cone.ext_star (J := J) T.Φ (N - i + 1) (N - i) (down_rel_succ _)
  · apply ext_to_X T.Φ (i + 1) i (down_rel_succ _)
    · simp [TriadOn.R]
    · apply ext_to_X T.i₀ (i + 1) i (down_rel_succ _)
      · simp [TriadOn.R, J.star_comp]
      · simp [TriadOn.R, J.star_comp, bcrel_star_fstX_star_d_assoc _ _ _ _ hs (down_rel_succ _),
          star_fstX_star_inlX_of_eq_assoc,
          ]
        simp only [dualComplex_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom, d_comp_XIsoOfEq_hom,
          smul_smul]
        rw [eq_comm, ← sub_eq_add_neg, sub_eq_zero]
        congr 1
        (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
  · apply LTheory.cone.ext_star (J := J) T.i₀ (N - i + 1) (N - i) (down_rel_succ _)
    · apply ext_to_X T.Φ (i + 1) i (down_rel_succ _)
      · simp [TriadOn.R]
      · apply ext_to_X T.i₀ (i + 1) i (down_rel_succ _)
        · simp [TriadOn.R, J.star_comp, bcrel_star_sndX_star_d_assoc _ _ _ hs,
            bcrel_star_fstX_star_d_assoc _ _ _ _ hs (down_rel_succ _),
            star_fstX_star_inlX_of_eq_assoc,
            d_fstX T.i₀ (i + 1 + 1) (i + 1) i (down_rel_succ _) (down_rel_succ _),
            star_fstX_star_Φ_f_assoc]
          exact hTop_hom_comm W.δφ i
        · simp [TriadOn.R, J.star_comp, bcrel_star_sndX_star_d_assoc _ _ _ hs,
            bcrel_star_fstX_star_d_assoc _ _ _ _ hs (down_rel_succ _),
            star_fstX_star_inlX_of_eq_assoc,
            d_sndX T.i₀ (i + 1 + 1) (i + 1) (down_rel_succ _),
            star_fstX_star_Φ_f_assoc]
          rw [relTop_eq_hTop, star_hTop W.δφ W.symm (N - i) (i + 1) (by omega)]
          simp only [Linear.units_smul_comp, assoc, smul_smul,
            dualComplex_XIsoOfEq_hom, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc,
            XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_comp_f_comp_XIsoOfEq]
          rw [show τ N i * (i.negOnePow * ((i + 1) * (N + 1 - (i + 1))).negOnePow) = 1 by
            simp only [τ]; (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)]
          simp
    · apply ext_to_X T.Φ (i + 1) i (down_rel_succ _)
      · simp [TriadOn.R, J.star_comp, bcrel_star_sndX_star_d_assoc _ _ _ hs,
          star_fstX_star_inlX_of_eq_assoc,
          d_fstX T.Φ (i + 1 + 1) (i + 1) i (down_rel_succ _) (down_rel_succ _)]
        simp only [star_d_XIsoOfEq, smul_smul]
        rw [show (i + 1).negOnePow * i.negOnePow = -1 by (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto),
          show (i + 1 + 1).negOnePow * (i + 1).negOnePow = -1 by (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)]
        simp
      · apply ext_to_X T.i₀ (i + 1) i (down_rel_succ _)
        · simp [TriadOn.R, J.star_comp, bcrel_star_sndX_star_d_assoc _ _ _ hs,
            star_fstX_star_inlX_of_eq_assoc,
            d_sndX_assoc T.Φ (i + 1 + 1) (i + 1) (down_rel_succ _),
            d_fstX T.i₀ (i + 1 + 1) (i + 1) i (down_rel_succ _) (down_rel_succ _),
            star_sndX_star_Φ_f_assoc]
          simp only [← star_f_XIsoOfEq_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc]
          rw [show (i + 1 + 1).negOnePow = i.negOnePow by
            rw [Int.negOnePow_succ, Int.negOnePow_succ, neg_neg]]
          simp
        · simp [TriadOn.R, J.star_comp, bcrel_star_sndX_star_d_assoc _ _ _ hs,
            star_fstX_star_inlX_of_eq_assoc,
            d_sndX_assoc T.Φ (i + 1 + 1) (i + 1) (down_rel_succ _),
            d_sndX T.i₀ (i + 1 + 1) (i + 1) (down_rel_succ _),
            star_sndX_star_Φ_f_assoc]
          rw [star_hTop T.δφ T.symm (N - i + 1) (i + 1) (by omega)]
          simp only [Linear.units_smul_comp, assoc, smul_smul,
            dualComplex_XIsoOfEq_hom, 
            XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom, comp_id]
          rw [show τ N i * (i.negOnePow * ((i + 1) * (N + 1 + 1 - (i + 1))).negOnePow) =
            -(i + 1 + 1).negOnePow by simp only [τ]; (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)]
          simp

lemma star_R (s k : ℤ) (h : s + k = N + 1) :
    J.star (T.R s k h) = (k * (N + 1 - k)).negOnePow • T.R k s (by omega) := by
  obtain rfl : s = N + 1 - k := by omega
  apply LTheory.cone.ext_star (J := J) T.Φ (k + 1) k (down_rel_succ _)
  · apply ext_to_X T.Φ (N + 1 - k + 1) (N + 1 - k) (down_rel_succ _)
    · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul]
    · apply ext_to_X T.i₀ (N + 1 - k + 1) (N + 1 - k) (down_rel_succ _)
      · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul]
      · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul, smul_smul]
        congr 1
        simp only [τ]
        (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
  · apply LTheory.cone.ext_star (J := J) T.i₀ (k + 1) k (down_rel_succ _)
    · apply ext_to_X T.Φ (N + 1 - k + 1) (N + 1 - k) (down_rel_succ _)
      · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul]
      · apply ext_to_X T.i₀ (N + 1 - k + 1) (N + 1 - k) (down_rel_succ _)
        · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul]
          rw [relTop_eq_hTop, star_hTop W.δφ W.symm k (N + 1 - k) (by omega)]
          simp only [XIsoOfEq, eqToIso.hom, eqToHom_refl, comp_id]
          congr 1
          congr 1
          ring
        · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul]
    · apply ext_to_X T.Φ (N + 1 - k + 1) (N + 1 - k) (down_rel_succ _)
      · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul, smul_smul]
        congr 1
        simp only [τ]
        (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
      · apply ext_to_X T.i₀ (N + 1 - k + 1) (N + 1 - k) (down_rel_succ _)
        · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul]
        · simp [TriadOn.R, J.star_comp, J.star_add, J.star_units_smul]

lemma R_comm_pZ (s k : ℤ) (h : s + k = N + 1) :
    J.star (T.pZ.f s) ≫ T.R s k h = T.R s k h ≫ T.pZ.f k := by
  simp [TriadOn.R, star_f_XIsoOfEq_assoc, XIsoOfEq_hom_naturality_assoc]

lemma R_cast (s s' k : ℤ) (hs : s = s') (h : s + k = N + 1) (h' : s' + k = N + 1) :
    (T.ZD.XIsoOfEq hs).hom ≫ T.R s' k h' = T.R s k h := by
  subst hs; simp

lemma R_cast_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (s s' k : ℤ) (hs : Eq.{1} s s') (h : Eq.{1} (HAdd.hAdd.{0, 0, 0} s k) (HAdd.hAdd.{0, 0, 0} N 1)) (h' : Eq.{1} (HAdd.hAdd.{0, 0, 0} s' k) (HAdd.hAdd.{0, 0, 0} N 1)) {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T)) (HAdd.hAdd.{0, 0, 0} k 1)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.ZD.{_lu0, _lu1} T) hs)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.R.{_lu0, _lu1} T s' k h') h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.R.{_lu0, _lu1} T s k h) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.R_cast.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma R_pZ_eqToHom (s k k' : ℤ) (hk : k = k') (h : s + k = N + 1) (h' : s + k' = N + 1) :
    T.R s k h ≫ T.pZ.f k ≫ eqToHom (congrArg T.ZD.X hk) = T.R s k' h' ≫ T.pZ.f k' := by
  subst hk; simp

@[simp]
lemma jZ_pZ : T.jZ ≫ T.pZ = T.jZ := by
  ext r
  simp

@[simp]
lemma jZ_f_pZ_f (r : ℤ) : T.jZ.f r ≫ T.pZ.f r = T.jZ.f r := by
  rw [← comp_f, jZ_pZ]

@[simp]
lemma p_jZ : P.p ≫ T.jZ = T.jZ := by
  ext r
  simp

lemma jZ_kar : P.p ≫ T.jZ ≫ T.pZ = T.jZ := by simp

protected def δφZ : Homotopy (Compression.dualHom J N T.jZ ≫ P.φ ≫ T.jZ) 0 where
  hom s k := if h : s + 1 = k then T.R (N - s) k (by omega) ≫ T.pZ.f k else 0
  zero s k hsk := dif_neg (by simp at hsk; omega)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp),
      dif_pos (by omega : i - 1 + 1 = i), dif_pos rfl, zero_f, add_zero]
    have hp : T.pZ.f (i + 1) ≫ T.ZD.d (i + 1) i = T.ZD.d (i + 1) i ≫ T.pZ.f i := T.pZ.comm _ _
    have hj : (Compression.dualHom J N T.jZ ≫ P.φ ≫ T.jZ).f i ≫ T.pZ.f i =
        (Compression.dualHom J N T.jZ ≫ P.φ ≫ T.jZ).f i := by
      simp
    rw [assoc, hp, ← hj, T.R_comm i]
    simp only [add_comp, assoc]

lemma δφZ_hom_succ (s : ℤ) : T.δφZ.hom s (s + 1) = T.R (N - s) (s + 1) (by omega) ≫ T.pZ.f (s + 1) :=
  dif_pos rfl

lemma relTop_δφZ (r : ℤ) : LTheory.relTop T.δφZ r = T.R (N + 1 - r) r (by omega) ≫ T.pZ.f r := by
  rw [LTheory.relTop, show T.δφZ.hom (r - 1) r = T.R (N - (r - 1)) r (by omega) ≫ T.pZ.f r from
    dif_pos (by omega), R_cast_assoc]

lemma δφZ_kar (r r' : ℤ) :
    (Compression.dualHom J N T.pZ).f r ≫ T.δφZ.hom r r' ≫ T.pZ.f r' = T.δφZ.hom r r' := by
  by_cases h : r + 1 = r'
  · simp only [TriadOn.δφZ, dif_pos h, dualHom_f, assoc, idem_f T.pZ_idem]
    rw [← assoc, R_comm_pZ, assoc, idem_f T.pZ_idem]
  · simp [TriadOn.δφZ, dif_neg h]

lemma δφZ_symm : LTheory.IsSymmHomotopy J N T.δφZ := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
  funext r r'
  simp only [LTheory.transposeHomFamily]
  by_cases h : r + 1 = r'
  · subst h
    rw [show T.δφZ.hom (N - (r + 1)) (N - r) =
      T.R (N - (N - (r + 1))) (N - r) (by omega) ≫ T.pZ.f (N - r) from dif_pos (by omega),
      δφZ_hom_succ]
    conv_lhs => rw [J.star_comp, star_R, Linear.comp_units_smul, R_comm_pZ, bidual_hom_f,
      Linear.comp_units_smul]
    simp only [assoc, Linear.units_smul_comp, smul_smul]
    rw [R_pZ_eqToHom (h' := by omega), show (r + 1).negOnePow * (((r + 1) * (N - (r + 1))).negOnePow *
      ((N - r) * (N + 1 - (N - r))).negOnePow) = 1 by (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto), one_smul]
    omega
  · have h' : ¬ N - r' + 1 = N - r := by omega
    simp [TriadOn.δφZ, dif_neg h, dif_neg h']

private def ιC (r : ℤ) : (LTheory.cone W.j).X (N + 1 - r) ⟶ (LTheory.cone T.jZ).X (N + 1 - r) :=
  J.star (inlX W.j (N - r) (N + 1 - r) (down_rel_sub N r)) ≫
      J.star (fstX T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)) +
    J.star (inrX W.j (N + 1 - r)) ≫ J.star (fstX T.i₀ (N + 1 - r + 1) (N + 1 - r) (down_rel_succ _)) ≫
      J.star (sndX T.Φ (N + 1 - r + 1)) ≫ J.star (sndX T.jZ (N + 1 - r))

protected def ιE (r : ℤ) : T.E.X (r + 1) ⟶ (LTheory.cone T.jZ).X (N + 1 - r) :=
  (T.E.XIsoOfEq (by omega : r + 1 = N + 1 + 1 - (N + 1 - r))).hom ≫
    J.star (fstX T.Φ (N + 1 - r + 1) (N + 1 - r) (down_rel_succ _)) ≫ J.star (sndX T.jZ (N + 1 - r))

private def iKF (r : ℤ) : (LTheory.desusp (LTheory.cone (LTheory.relDuality W.δφ ≫ T.i₀))).X r ⟶
    (Compression.dualComplex J (N + 1) (LTheory.cone T.jZ)).X r :=
  fstX (LTheory.relDuality W.δφ ≫ T.i₀) (r + 1) r (down_rel_succ r) ≫ T.ιC r +
    τ N r • sndX (LTheory.relDuality W.δφ ≫ T.i₀) (r + 1) ≫ T.ιE r

private abbrev ψi : Compression.dualComplex J (N + 1) (LTheory.cone W.j) ⟶ T.E := LTheory.relDuality W.δφ ≫ T.i₀

lemma iKF_comm_γ (r : ℤ) :
    J.star (fstX W.j (N + 1 - (r + 1)) (N - (r + 1)) (down_rel_sub N (r + 1))) ≫
      inlX T.ψi (r + 1) (r + 1 + 1) (down_rel_succ _) ≫ T.iKF (r + 1) ≫
        (Compression.dualComplex J (N + 1) (LTheory.cone T.jZ)).d (r + 1) r =
    J.star (fstX W.j (N + 1 - (r + 1)) (N - (r + 1)) (down_rel_sub N (r + 1))) ≫
      inlX T.ψi (r + 1) (r + 1 + 1) (down_rel_succ _) ≫
        (LTheory.desusp (LTheory.cone T.ψi)).d (r + 1) r ≫ T.iKF r := by
  have h1 : (ComplexShape.down ℤ).Rel (N + 1 - r) (N + 1 - (r + 1)) := by simp; omega
  have h2 : (ComplexShape.down ℤ).Rel (N + 1 - r + 1) (N + 1 - (r + 1) + 1) := by simp; omega
  apply cone_ext_to_star (J := J) T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)
  · simp [iKF, ιC, TriadOn.ιE, J.star_comp, d_fstX_assoc _ _ _ _ (down_rel_succ (r + 1)) (down_rel_succ r),
      d_sndX_assoc _ _ _ (down_rel_succ (r + 1)),
      bcrel_star_fstX_star_d_assoc _ _ _ _ h1 (down_rel_sub N (r + 1)), 
      bcrel_star_fstX_star_d_assoc _ _ _ _ h2 (down_rel_succ _), bcrel_star_sndX_star_d_assoc _ _ _ h2,
      star_fstX_star_inlX_of_eq_assoc,
      bcrel_star_fstX_star_d _ _ _ _ h1 (down_rel_sub N (r + 1)), bcrel_star_sndX_star_d _ _ _ h1,
      star_fstX_star_inlX_of_eq, star_fstX_star_Φ_f_assoc,
      star_fstX_eq T.i₀ (down_rel_succ (N + 1 - r)) h2, star_fstX_eq T.Φ (down_rel_succ (N + 1 - r)) h2]
  · simp [iKF, ιC, TriadOn.ιE, J.star_comp, d_fstX_assoc _ _ _ _ (down_rel_succ (r + 1)) (down_rel_succ r),
      d_sndX_assoc _ _ _ (down_rel_succ (r + 1)),
      bcrel_star_fstX_star_d_assoc _ _ _ _ h1 (down_rel_sub N (r + 1)), 
      bcrel_star_fstX_star_d_assoc _ _ _ _ h2 (down_rel_succ _), bcrel_star_sndX_star_d_assoc _ _ _ h2,
      star_fstX_star_inlX_of_eq_assoc,
      bcrel_star_fstX_star_d _ _ _ _ h1 (down_rel_sub N (r + 1)), bcrel_star_sndX_star_d _ _ _ h1,
      star_fstX_star_Φ_f_assoc,
      star_fstX_eq T.i₀ (down_rel_succ (N + 1 - r)) h2, star_fstX_eq T.Φ (down_rel_succ (N + 1 - r)) h2]

set_option maxHeartbeats 400000 in
lemma iKF_comm_x (r : ℤ) :
    J.star (sndX W.j (N + 1 - (r + 1))) ≫
      inlX T.ψi (r + 1) (r + 1 + 1) (down_rel_succ _) ≫ T.iKF (r + 1) ≫
        (Compression.dualComplex J (N + 1) (LTheory.cone T.jZ)).d (r + 1) r =
    J.star (sndX W.j (N + 1 - (r + 1))) ≫
      inlX T.ψi (r + 1) (r + 1 + 1) (down_rel_succ _) ≫
        (LTheory.desusp (LTheory.cone T.ψi)).d (r + 1) r ≫ T.iKF r := by
  have h1 : (ComplexShape.down ℤ).Rel (N + 1 - r) (N + 1 - (r + 1)) := by simp; omega
  have h2 : (ComplexShape.down ℤ).Rel (N + 1 - r + 1) (N + 1 - (r + 1) + 1) := by simp; omega
  apply cone_ext_to_star (J := J) T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)
  · simp [iKF, ιC, TriadOn.ιE, J.star_comp, d_fstX_assoc _ _ _ _ (down_rel_succ (r + 1)) (down_rel_succ r),
      d_sndX_assoc _ _ _ (down_rel_succ (r + 1)),
      bcrel_star_sndX_star_d_assoc _ _ _ h1,
      bcrel_star_fstX_star_d_assoc _ _ _ _ h2 (down_rel_succ _), bcrel_star_sndX_star_d_assoc _ _ _ h2,
      star_fstX_star_inlX_of_eq_assoc,
      bcrel_star_fstX_star_d _ _ _ _ h1 (down_rel_sub N (r + 1)), bcrel_star_sndX_star_d _ _ _ h1,
      star_fstX_star_inlX_of_eq, star_fstX_star_Φ_f_assoc,
      star_fstX_eq T.i₀ (down_rel_succ (N + 1 - r)) h2, star_fstX_eq T.Φ (down_rel_succ (N + 1 - r)) h2]
  · simp [iKF, ιC, TriadOn.ιE, J.star_comp, d_fstX_assoc _ _ _ _ (down_rel_succ (r + 1)) (down_rel_succ r),
      d_sndX_assoc _ _ _ (down_rel_succ (r + 1)),
      bcrel_star_sndX_star_d_assoc _ _ _ h1,
      bcrel_star_fstX_star_d_assoc _ _ _ _ h2 (down_rel_succ _), bcrel_star_sndX_star_d_assoc _ _ _ h2,
      star_fstX_star_inlX_of_eq_assoc,
      bcrel_star_fstX_star_d _ _ _ _ h1 (down_rel_sub N (r + 1)), bcrel_star_sndX_star_d _ _ _ h1,
      star_fstX_star_Φ_f_assoc,
      star_fstX_eq T.i₀ (down_rel_succ (N + 1 - r)) h2, star_fstX_eq T.Φ (down_rel_succ (N + 1 - r)) h2]
    simp only [star_d_XIsoOfEq_assoc]
    rw [relTop_eq_hTop, star_hTop W.δφ W.symm (N + 1 - (r + 1)) (r + 1) (by omega)]
    simp only [Linear.units_smul_comp, assoc, smul_smul,
      XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, dualComplex_XIsoOfEq_hom,
      ← XIsoOfEq_hom_naturality_assoc, XIsoOfEq_rfl, Iso.refl_hom, id_comp]
    congr 1
    rw [← one_smul ℤˣ (J.star _), ← Units.neg_smul]
    congr 1
    simp only [τ]
    (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)

set_option maxHeartbeats 400000 in
lemma iKF_comm_e (r : ℤ) :
    inrX T.ψi (r + 1 + 1) ≫ T.iKF (r + 1) ≫ (Compression.dualComplex J (N + 1) (LTheory.cone T.jZ)).d (r + 1) r =
    inrX T.ψi (r + 1 + 1) ≫ (LTheory.desusp (LTheory.cone T.ψi)).d (r + 1) r ≫ T.iKF r := by
  have h1 : (ComplexShape.down ℤ).Rel (N + 1 - r) (N + 1 - (r + 1)) := by simp; omega
  have h2 : (ComplexShape.down ℤ).Rel (N + 1 - r + 1) (N + 1 - (r + 1) + 1) := by simp; omega
  apply cone_ext_to_star (J := J) T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)
  · simp [iKF, ιC, TriadOn.ιE, J.star_comp, d_fstX_assoc _ _ _ _ (down_rel_succ (r + 1)) (down_rel_succ r),
      d_sndX_assoc _ _ _ (down_rel_succ (r + 1)),
      bcrel_star_fstX_star_d_assoc _ _ _ _ h2 (down_rel_succ _), bcrel_star_sndX_star_d_assoc _ _ _ h2,
      bcrel_star_fstX_star_d _ _ _ _ h1 (down_rel_sub N (r + 1)), bcrel_star_sndX_star_d _ _ _ h1,
      star_fstX_star_Φ_f_assoc,
      star_fstX_eq T.i₀ (down_rel_succ (N + 1 - r)) h2, star_fstX_eq T.Φ (down_rel_succ (N + 1 - r)) h2]
  · simp [iKF, ιC, TriadOn.ιE, J.star_comp, d_fstX_assoc _ _ _ _ (down_rel_succ (r + 1)) (down_rel_succ r),
      d_sndX_assoc _ _ _ (down_rel_succ (r + 1)),
      bcrel_star_fstX_star_d_assoc _ _ _ _ h2 (down_rel_succ _), bcrel_star_sndX_star_d_assoc _ _ _ h2,
      bcrel_star_fstX_star_d _ _ _ _ h1 (down_rel_sub N (r + 1)), bcrel_star_sndX_star_d _ _ _ h1,
      star_fstX_star_Φ_f_assoc,
      star_fstX_eq T.i₀ (down_rel_succ (N + 1 - r)) h2, star_fstX_eq T.Φ (down_rel_succ (N + 1 - r)) h2]
    simp only [dualComplex_XIsoOfEq_hom, d_comp_XIsoOfEq_hom_assoc, smul_smul]
    rw [← one_smul ℤˣ (J.star _), ← Units.neg_smul]
    congr 1
    simp only [τ]
    (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)

private def iK : LTheory.desusp (LTheory.cone T.ψi) ⟶ Compression.dualComplex J (N + 1) (LTheory.cone T.jZ) where
  f := T.iKF
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp at h; omega
    apply ext_from_X T.ψi (r' + 1) (r' + 1 + 1) (down_rel_succ _)
    · apply LTheory.cone.ext_star (J := J) W.j (N + 1 - (r' + 1)) (N - (r' + 1)) (down_rel_sub N (r' + 1))
      · simpa only [assoc] using T.iKF_comm_γ r'
      · simpa only [assoc] using T.iKF_comm_x r'
    · simpa only [assoc] using T.iKF_comm_e r'

private def qSF (r : ℤ) : (Compression.dualComplex J (N + 1) (LTheory.cone T.jZ)).X r ⟶ (Compression.dualComplex J (N + 1 + 1) T.E).X r :=
  (r + 1).negOnePow • (J.star (inrX T.jZ (N + 1 - r)) ≫ J.star (inrX T.Φ (N + 1 - r + 1)) ≫
    J.star (inrX T.i₀ (N + 1 - r + 1)) ≫ (T.E.XIsoOfEq (by omega : N + 1 - r + 1 = N + 1 + 1 - r)).hom)

set_option maxHeartbeats 400000 in
lemma qSF_comm (r : ℤ) : T.qSF (r + 1) ≫ (Compression.dualComplex J (N + 1 + 1) T.E).d (r + 1) r =
    (Compression.dualComplex J (N + 1) (LTheory.cone T.jZ)).d (r + 1) r ≫ T.qSF r := by
  have h1 : (ComplexShape.down ℤ).Rel (N + 1 - r) (N + 1 - (r + 1)) := by simp; omega
  have h2 : (ComplexShape.down ℤ).Rel (N + 1 - r + 1) (N + 1 - (r + 1) + 1) := by simp; omega
  apply LTheory.cone.ext_star (J := J) T.jZ (N + 1 - (r + 1)) (N - (r + 1)) (down_rel_sub N (r + 1))
  · simp [qSF]
  · apply LTheory.cone.ext_star (J := J) T.Φ (N + 1 - (r + 1) + 1) (N + 1 - (r + 1)) (down_rel_succ _)
    · simp [qSF, 
        ]
    · apply LTheory.cone.ext_star (J := J) T.i₀ (N + 1 - (r + 1) + 1) (N + 1 - (r + 1)) (down_rel_succ _)
      · simp [qSF, 
          ]
      · simp [qSF, 
          ]
        simp only [star_d_XIsoOfEq, smul_smul]
        conv_rhs => rw [← one_smul ℤˣ (J.star _), ← Units.neg_smul]
        congr 1
        (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)

private def qS : Compression.dualComplex J (N + 1) (LTheory.cone T.jZ) ⟶ Compression.dualComplex J (N + 1 + 1) T.E where
  f := T.qSF
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp at h; omega
    exact T.qSF_comm r'

private def πC (r : ℤ) : (LTheory.cone T.jZ).X (N + 1 - r) ⟶ (LTheory.cone W.j).X (N + 1 - r) :=
  J.star (inlX T.jZ (N - r) (N + 1 - r) (down_rel_sub N r)) ≫
      J.star (fstX W.j (N + 1 - r) (N - r) (down_rel_sub N r)) +
    J.star (inrX T.jZ (N + 1 - r)) ≫ J.star (inrX T.Φ (N + 1 - r + 1)) ≫
      J.star (inlX T.i₀ (N + 1 - r) (N + 1 - r + 1) (down_rel_succ _)) ≫ J.star (sndX W.j (N + 1 - r))

protected def πE (r : ℤ) : (LTheory.cone T.jZ).X (N + 1 - r) ⟶ T.E.X (r + 1) :=
  J.star (inrX T.jZ (N + 1 - r)) ≫ J.star (inlX T.Φ (N + 1 - r) (N + 1 - r + 1) (down_rel_succ _)) ≫
    (T.E.XIsoOfEq (by omega : N + 1 + 1 - (N + 1 - r) = r + 1)).hom

private def tF (r : ℤ) : (Compression.dualComplex J (N + 1) (LTheory.cone T.jZ)).X r ⟶ (LTheory.desusp (LTheory.cone T.ψi)).X r :=
  T.πC r ≫ inlX T.ψi r (r + 1) (down_rel_succ r) + τ N r • T.πE r ≫ inrX T.ψi (r + 1)

private def sF (r : ℤ) : (Compression.dualComplex J (N + 1 + 1) T.E).X r ⟶ (Compression.dualComplex J (N + 1) (LTheory.cone T.jZ)).X r :=
  (r + 1).negOnePow • ((T.E.XIsoOfEq (by omega : N + 1 + 1 - r = N + 1 - r + 1)).hom ≫
    J.star (sndX T.i₀ (N + 1 - r + 1)) ≫ J.star (sndX T.Φ (N + 1 - r + 1)) ≫
      J.star (sndX T.jZ (N + 1 - r)))

lemma iKF_tF (r : ℤ) : T.iKF r ≫ T.tF r = 𝟙 _ := by
  apply ext_from_X T.ψi r (r + 1) (down_rel_succ r)
  · apply LTheory.cone.ext_star (J := J) W.j (N + 1 - r) (N - r) (down_rel_sub N r)
    · apply ext_to_X T.ψi (r + 1) r (down_rel_succ r)
      · apply cone_ext_to_star (J := J) W.j (N + 1 - r) (N - r) (down_rel_sub N r)
        · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE]
        · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE]
      · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE]
    · apply ext_to_X T.ψi (r + 1) r (down_rel_succ r)
      · apply cone_ext_to_star (J := J) W.j (N + 1 - r) (N - r) (down_rel_sub N r)
        · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE]
        · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE]
      · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE]
  · apply ext_to_X T.ψi (r + 1) r (down_rel_succ r)
    · apply cone_ext_to_star (J := J) W.j (N + 1 - r) (N - r) (down_rel_sub N r)
      · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE]
      · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE]
    · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE, smul_smul]

lemma sF_qSF (r : ℤ) : T.sF r ≫ T.qSF r = 𝟙 _ := by
  simp [sF, qSF, smul_smul]

lemma tF_iKF_add (r : ℤ) : T.tF r ≫ T.iKF r + T.qSF r ≫ T.sF r = 𝟙 _ := by
  apply LTheory.cone.ext_star (J := J) T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)
  · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE, qSF, sF]
  · apply LTheory.cone.ext_star (J := J) T.Φ (N + 1 - r + 1) (N + 1 - r) (down_rel_succ _)
    · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE, qSF, sF, smul_smul]
    · apply LTheory.cone.ext_star (J := J) T.i₀ (N + 1 - r + 1) (N + 1 - r) (down_rel_succ _)
      · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE, qSF, sF]
      · simp [iKF, tF, ιC, TriadOn.ιE, πC, TriadOn.πE, qSF, sF, smul_smul]

private def split : LTheory.DegreewiseSplit T.iK T.qS where
  t := T.tF
  s := T.sF
  it := T.iKF_tF
  sq := T.sF_qSF
  total := T.tF_iKF_add

lemma ψi_comm : Compression.dualHom J (N + 1) W.coneIdem ≫ T.ψi = T.ψi ≫ T.pE := by
  rw [ψi, ← assoc, dualHom_coneMap_comp_relDuality _ _ P.dualHom_p_comp_φ
    W.dualHom_pD_comp_δφ_hom, assoc, T.i₀_comp_pE]

private abbrev eK : LTheory.desusp (LTheory.cone T.ψi) ⟶ LTheory.desusp (LTheory.cone T.ψi) :=
  LTheory.desuspMap (LTheory.coneMap (Compression.dualHom J (N + 1) W.coneIdem) T.pE T.ψi_comm)

private abbrev eS : Compression.dualComplex J (N + 1) (LTheory.cone T.jZ) ⟶ Compression.dualComplex J (N + 1) (LTheory.cone T.jZ) :=
  Compression.dualHom J (N + 1) (LTheory.coneMap P.p T.pZ (comm_of_kar P.p_idem T.pZ_idem T.jZ_kar))

lemma eK_iK : T.eK ≫ T.iK = T.iK ≫ T.eS := by
  ext r
  apply ext_from_X T.ψi r (r + 1) (down_rel_succ r)
  · apply LTheory.cone.ext_star (J := J) W.j (N + 1 - r) (N - r) (down_rel_sub N r)
    · apply cone_ext_to_star (J := J) T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)
      · simp [iK, iKF, ιC, TriadOn.ιE, XIsoOfEq_hom_naturality_assoc]
      · simp [iK, iKF, ιC, TriadOn.ιE, XIsoOfEq_hom_naturality_assoc]
    · apply cone_ext_to_star (J := J) T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)
      · simp [iK, iKF, ιC, TriadOn.ιE, XIsoOfEq_hom_naturality_assoc]
      · simp [iK, iKF, ιC, TriadOn.ιE, XIsoOfEq_hom_naturality_assoc]
  · apply cone_ext_to_star (J := J) T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)
    · simp [iK, iKF, ιC, TriadOn.ιE, XIsoOfEq_hom_naturality_assoc]
    · simp [iK, iKF, ιC, TriadOn.ιE, XIsoOfEq_hom_naturality_assoc]

lemma eS_qS : T.eS ≫ T.qS = T.qS ≫ Compression.dualHom J (N + 1 + 1) T.pE := by
  ext r
  simp [qS, qSF, star_f_XIsoOfEq]

private abbrev lK : LTheory.desusp (LTheory.cone T.ψi) ⟶ LTheory.desusp (LTheory.cone T.i₀) :=
  LTheory.desuspMap (LTheory.coneMap (LTheory.relDuality W.δφ) T.pE (by simp [ψi]))

set_option maxHeartbeats 400000 in
lemma iK_relDuality : T.iK ≫ LTheory.relDuality T.δφZ = T.lK ≫ LTheory.desuspMap (inr T.Φ) := by
  ext r
  apply ext_from_X T.ψi r (r + 1) (down_rel_succ r)
  · apply LTheory.cone.ext_star (J := J) W.j (N + 1 - r) (N - r) (down_rel_sub N r)
    · apply ext_to_X T.Φ (r + 1) r (down_rel_succ r)
      · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R]
      · apply ext_to_X T.i₀ (r + 1) r (down_rel_succ r)
        · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R]
        · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R]
    · apply ext_to_X T.Φ (r + 1) r (down_rel_succ r)
      · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R]
      · apply ext_to_X T.i₀ (r + 1) r (down_rel_succ r)
        · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R]
        · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R]
  · apply ext_to_X T.Φ (r + 1) r (down_rel_succ r)
    · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R]
    · apply ext_to_X T.i₀ (r + 1) r (down_rel_succ r)
      · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R]
      · simp [iK, iKF, ιC, TriadOn.ιE, relTop_δφZ, TriadOn.R, smul_smul, Int.units_mul_self]

lemma qS_relDuality : T.qS ≫ Compression.dualHom J (N + 1 + 1) T.pE = LTheory.relDuality T.δφZ ≫ LTheory.coneFst T.Φ := by
  ext r
  apply LTheory.cone.ext_star (J := J) T.jZ (N + 1 - r) (N - r) (down_rel_sub N r)
  · simp [qS, qSF, relTop_δφZ, TriadOn.R]
  · apply LTheory.cone.ext_star (J := J) T.Φ (N + 1 - r + 1) (N + 1 - r) (down_rel_succ _)
    · simp [qS, qSF, relTop_δφZ, TriadOn.R]
    · apply LTheory.cone.ext_star (J := J) T.i₀ (N + 1 - r + 1) (N + 1 - r) (down_rel_succ _)
      · simp [qS, qSF, relTop_δφZ, TriadOn.R]
      · simp [qS, qSF, relTop_δφZ, TriadOn.R]

section Poincare

variable [HasFiniteBiproducts V]

theorem isKarEquiv_δφZ (hW : W.IsPoincare) : LTheory.IsKarEquiv T.eS T.pZ (LTheory.relDuality T.δφZ) := by
  have hcW : W.coneIdem ≫ W.coneIdem = W.coneIdem := W.coneIdem_idem
  have heK : T.eK ≫ T.eK = T.eK := by
    rw [← desuspMap_comp, coneMap_idem _ (dualHom_idem hcW) T.pE_idem]
  have heM : T.eS ≫ T.eS = T.eS := dualHom_idem (coneMap_idem _ P.p_idem T.pZ_idem)
  have heQ : Compression.dualHom J (N + 1 + 1) T.pE ≫ Compression.dualHom J (N + 1 + 1) T.pE =
      Compression.dualHom J (N + 1 + 1) T.pE := dualHom_idem T.pE_idem
  have heK' : LTheory.desuspMap T.coneIdem₀ ≫ LTheory.desuspMap T.coneIdem₀ = LTheory.desuspMap T.coneIdem₀ := by
    rw [← desuspMap_comp, coneMap_idem _ W.pD_idem T.pE_idem]
  have hΨl : Compression.dualHom J (N + 1) W.coneIdem ≫ LTheory.relDuality W.δφ = LTheory.relDuality W.δφ :=
    dualHom_coneMap_comp_relDuality _ _ P.dualHom_p_comp_φ W.dualHom_pD_comp_δφ_hom
  have hΨr : LTheory.relDuality W.δφ ≫ W.pD = LTheory.relDuality W.δφ :=
    relDuality_comp_pD W.j_comp_pD _ W.δφ_hom_comp_pD
  have hm : Compression.dualHom J (N + 1) W.coneIdem ≫ LTheory.relDuality W.δφ ≫ W.pD = LTheory.relDuality W.δφ := by
    rw [hΨr, hΨl]
  have hj : Compression.dualHom J (N + 1) W.coneIdem ≫ T.ψi ≫ T.pE = T.ψi := by
    simp only [ψi, assoc, T.i₀_comp_pE]
    rw [← assoc, hΨl]
  have el : LTheory.IsKarEquiv T.eK (LTheory.desuspMap T.coneIdem₀) T.lK :=
    (isKarEquiv_coneMap (dualHom_idem hcW) T.pE_idem W.pD_idem T.pE_idem hj T.i₀_kar hm
      (by simp) _ hW (LTheory.KarHtpyEquiv.refl T.pE_idem).isKarEquiv).desuspMap'
  refine isKarEquiv_middle_of_comm heK heM heQ heK' T.pZ_idem heQ T.eK_iK T.eS_qS
    (desuspMap_inr_comm T.Φ T.Φ_comm) (coneFst_comm T.Φ T.Φ_comm)
    (LTheory.KarSplit.ofDegreewise T.split heK heM heQ T.eK_iK T.eS_qS)
    (LTheory.desuspConeKarSplit T.Φ (dualHom_idem T.pE_idem) (coneMap_idem _ W.pD_idem T.pE_idem)
      T.Φ_comm) ?_ ?_ (by rw [heQ, heQ]) T.iK_relDuality T.qS_relDuality el
    (LTheory.KarHtpyEquiv.refl (dualHom_idem T.pE_idem)).isKarEquiv
  · rw [← desuspMap_comp, ← desuspMap_comp, coneMap_comp, coneMap_comp]
    congr 1
    exact coneMap_eq_of_eq _ _ (by rw [hm]) (by simp)
  · exact relDuality_kar T.δφZ T.pZ_idem _ T.jZ_pZ P.dualHom_p_comp_φ T.δφZ_kar

end Poincare

lemma pZ_support {lo : ℤ} (h : LTheory.SupportedIn T.pE lo (N + 1 + 1)) (hlo : 0 ≤ lo) (hlo' : lo ≤ 1) :
    LTheory.SupportedIn T.pZ (lo - 1) (N + 1 + 1 - lo) := by
  intro r hr
  have h₁ : T.pE.f (N + 1 + 1 - r) = 0 := h _ (by omega)
  have h₂ : W.pD.f r = 0 := W.support r (by omega)
  have h₃ : T.pE.f (r + 1) = 0 := h _ (by omega)
  rw [desuspMap_f, coneMap_f _ (r + 1) r (down_rel_succ r)]
  simp [coneMap_f _ (r + 1) r (down_rel_succ r), h₁, h₂, h₃]

private abbrev relBdData (hE : LTheory.SupportedIn T.pE 1 (N + 1 + 1)) : LTheory.PairData P where
  D := T.ZD
  pD := T.pZ
  pD_idem := T.pZ_idem
  support := by simpa using T.pZ_support hE (by omega) le_rfl
  j := T.jZ
  j_kar := T.jZ_kar
  δφ := T.δφZ
  δφ_kar := T.δφZ_kar
  symm := T.δφZ_symm

@[simp] lemma relBdData_D_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (hE : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) 1 (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1)) (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.PairData.D.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.relBdData.{_lu0, _lu1} T hE)) n) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T)) (HAdd.hAdd.{0, 0, 0} n 1)) := by intros; rfl
@[simp] lemma relBdData_D_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (hE : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) 1 (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1)) (n n' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.PairData.D.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.relBdData.{_lu0, _lu1} T hE)) n n') (Neg.neg.{_lu1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T)) (HAdd.hAdd.{0, 0, 0} n 1) (HAdd.hAdd.{0, 0, 0} n' 1))) := by intros; rfl
@[simp] lemma relBdData_j.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (hE : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) 1 (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.PairData.j.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.relBdData.{_lu0, _lu1} T hE)) (HSFormal.LTheory.TriadOn.jZ.{_lu0, _lu1} T) := by intros; rfl
@[simp] lemma relBdData_pD.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (hE : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) 1 (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.PairData.pD.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.relBdData.{_lu0, _lu1} T hE)) (HSFormal.LTheory.TriadOn.pZ.{_lu0, _lu1} T) := by intros; rfl
@[simp] lemma relBdData_δφ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (hE : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) 1 (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.PairData.δφ.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.relBdData.{_lu0, _lu1} T hE)) (HSFormal.LTheory.TriadOn.δφZ.{_lu0, _lu1} T) := by intros; rfl
variable [HasFiniteBiproducts V]

lemma relBdData_isPoincare (hW : W.IsPoincare) (hE : LTheory.SupportedIn T.pE 1 (N + 1 + 1)) :
    (T.relBdData hE).IsPoincare :=
  T.isKarEquiv_δφZ hW

private def relBd (hW : W.IsPoincare) (hE : LTheory.SupportedIn T.pE 1 (N + 1 + 1)) : LTheory.PairOn P :=
  (T.relBdData hE).toPairOn (T.relBdData_isPoincare hW hE)

@[simp] lemma relBd_D (hW : W.IsPoincare) (hE : LTheory.SupportedIn T.pE 1 (N + 1 + 1)) :
    (T.relBd hW hE).D = T.ZD := rfl

@[simp] lemma relBd_pD (hW : W.IsPoincare) (hE : LTheory.SupportedIn T.pE 1 (N + 1 + 1)) :
    (T.relBd hW hE).pD = T.pZ := rfl

end TriadOn

section Trace

variable [HasFiniteBiproducts V]

section KarSplitContr

variable {K M Q : ChainComplex V ℤ} {eK : K ⟶ K} {eM : M ⟶ M} {eQ : Q ⟶ Q} {i : K ⟶ M}
  {q : M ⟶ Q}

omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] in
lemma KarSplit.i_comp_q (S : LTheory.KarSplit eK eM eQ i q) (hi : eK ≫ i = i) (hi' : i ≫ eM = i)
    (hq : q ≫ eQ = q) : i ≫ q = 0 := by
  have h₁ (n : ℤ) : i.f n ≫ q.f n ≫ S.s n = 0 := by
    have e := congrArg (fun x ↦ i.f n ≫ x) (S.total n)
    simp only [comp_add] at e
    rw [← assoc, S.it, ← comp_f, ← comp_f, hi, hi'] at e
    rw [← assoc]
    simpa using e
  ext n
  have e : i.f n ≫ q.f n = i.f n ≫ q.f n ≫ eQ.f n := by rw [← comp_f q eQ, hq]
  rw [comp_f, zero_f, e, ← S.sq n, ← assoc, ← assoc, assoc (i.f n), h₁, zero_comp]

omit [HasBinaryBiproducts V] in

lemma KarSplit.isKarEquiv_i (S : LTheory.KarSplit eK eM eQ i q) (heK : eK ≫ eK = eK)
    (heM : eM ≫ eM = eM) (heQ : eQ ≫ eQ = eQ) (hi : eK ≫ i = i ≫ eM) (hq : eM ≫ q = q ≫ eQ)
    (hik : eK ≫ i = i) (hqk : q ≫ eQ = q) (hQ : Homotopy eQ 0) : LTheory.IsKarEquiv eK eM i := by
  have hi' : i ≫ eM = i := by rw [← hi, hik]
  have hiq := S.i_comp_q hik hi' hqk
  let S₀ : LTheory.KarSplit eK eK (0 : K ⟶ K) (𝟙 K) (0 : K ⟶ K) :=
    { t := fun n ↦ eK.f n
      s := fun _ ↦ 0
      t_kar := fun n ↦ by rw [← comp_f, ← comp_f, heK, heK]
      s_kar := fun n ↦ by simp
      it := fun n ↦ by simp
      sq := fun n ↦ by simp
      total := fun n ↦ by simp }
  have h := isKarEquiv_middle_of_comm heK heK (show (0 : K ⟶ K) ≫ 0 = 0 by simp) heK heM heQ
    (by simp) (by simp) hi hq S₀ S (l := eK) (m := eK ≫ i) (r := 0) (by simp [heK])
    (by simp only [assoc, hi', reassoc_of% heK]) (by simp) (by simp) (by simp [hiq])
    (LTheory.KarHtpyEquiv.refl heK).isKarEquiv (isKarEquiv_of_contractible _ (Homotopy.refl 0) hQ)
  rwa [hik] at h

omit [HasBinaryBiproducts V] in

lemma KarSplit.isKarEquiv_q (S : LTheory.KarSplit eK eM eQ i q) (heK : eK ≫ eK = eK)
    (heM : eM ≫ eM = eM) (heQ : eQ ≫ eQ = eQ) (hi : eK ≫ i = i ≫ eM) (hq : eM ≫ q = q ≫ eQ)
    (hik : eK ≫ i = i) (hqk : q ≫ eQ = q) (hK : Homotopy eK 0) : LTheory.IsKarEquiv eM eQ q := by
  have hi' : i ≫ eM = i := by rw [← hi, hik]
  have hiq := S.i_comp_q hik hi' hqk
  let S₀ : LTheory.KarSplit (0 : Q ⟶ Q) eQ eQ (0 : Q ⟶ Q) (𝟙 Q) :=
    { t := fun _ ↦ 0
      s := fun n ↦ eQ.f n
      t_kar := fun n ↦ by simp
      s_kar := fun n ↦ by rw [← comp_f, ← comp_f, heQ, heQ]
      it := fun n ↦ by simp
      sq := fun n ↦ by simp
      total := fun n ↦ by simp }
  have h := isKarEquiv_middle_of_comm heK heM heQ (show (0 : Q ⟶ Q) ≫ 0 = 0 by simp) heQ heQ
    hi hq (by simp) (by simp) S S₀ (l := 0) (m := q) (r := eQ) (by simp)
    (by rw [← assoc, hq, assoc, heQ, hqk]) (by simp [heQ]) (by simp [hiq]) (by simp [hqk])
    (isKarEquiv_of_contractible _ hK (Homotopy.refl 0)) (LTheory.KarHtpyEquiv.refl heQ).isKarEquiv
  exact h

end KarSplitContr

private def PairData.coneSelfContr (X : LTheory.PairData P) :
    Homotopy (LTheory.coneMap (j := 𝟙 X.D) (j' := 𝟙 X.D) X.pD X.pD (by simp)) 0 :=
  LTheory.homotopyCongr (LTheory.coneNullHomotopy (j := 𝟙 X.D) (j' := 𝟙 X.D) X.pD)
    (coneMap_eq_of_eq _ _ (by simp) (by simp)) rfl

namespace TriadOn

variable (T : LTheory.TriadOn W (LTheory.PairData.zero P))

private abbrev Z0 : ChainComplex V ℤ := HomologicalComplex.zero

private abbrev κ : LTheory.cone T.i₀ ⟶ LTheory.cone (0 : W.D ⟶ Z0) := LTheory.coneMap (𝟙 W.D) 0 (by simp)

protected abbrev ΦW : Compression.dualComplex J (N + 1 + 1) T.E ⟶ LTheory.cone (0 : W.D ⟶ Z0) := T.Φ ≫ T.κ

protected abbrev MD : ChainComplex V ℤ := LTheory.desusp (LTheory.cone T.ΦW)

lemma κ_comm : T.coneIdem₀ ≫ T.κ = T.κ ≫ LTheory.coneMap W.pD (0 : Z0 ⟶ (Z0 : ChainComplex V ℤ)) (by simp) := by
  rw [coneMap_comp, coneMap_comp]
  exact coneMap_eq_of_eq _ _ (by simp) (by simp)

lemma ΦW_comm : Compression.dualHom J (N + 1 + 1) T.pE ≫ T.ΦW =
    T.ΦW ≫ LTheory.coneMap W.pD (0 : Z0 ⟶ (Z0 : ChainComplex V ℤ)) (by simp) := by
  rw [← assoc, T.Φ_comm, assoc, T.κ_comm, assoc]

protected abbrev pM : T.MD ⟶ T.MD :=
  LTheory.desuspMap (LTheory.coneMap (Compression.dualHom J (N + 1 + 1) T.pE) (LTheory.coneMap W.pD (0 : Z0 ⟶ (Z0 : ChainComplex V ℤ)) (by simp))
    T.ΦW_comm)

lemma pM_idem : T.pM ≫ T.pM = T.pM := by
  rw [← desuspMap_comp, coneMap_idem _ (dualHom_idem T.pE_idem)
    (coneMap_idem _ W.pD_idem (by simp))]

lemma pM_support : LTheory.SupportedIn T.pM 0 (N + 1 + 1) := by
  intro r hr
  have h₁ : T.pE.f (N + 1 + 1 - r) = 0 := T.support _ (by omega)
  have h₂ : W.pD.f r = 0 := W.support _ (by omega)
  dsimp only [TriadOn.pM, LTheory.desuspMap]
  rw [coneMap_f _ (r + 1) r (down_rel_succ r), coneMap_f _ (r + 1) r (down_rel_succ r)]
  simp [h₁, h₂]

private abbrev κp : LTheory.cone T.i₀ ⟶ LTheory.cone (0 : W.D ⟶ Z0) := LTheory.coneMap W.pD 0 (by simp)

lemma κ_pS : T.κ ≫ LTheory.coneMap W.pD (0 : Z0 ⟶ (Z0 : ChainComplex V ℤ)) (by simp) = T.κp := by
  rw [coneMap_comp]
  exact coneMap_eq_of_eq _ _ (by simp) (by simp)

lemma Φ_κp : Compression.dualHom J (N + 1 + 1) T.pE ≫ T.ΦW = T.Φ ≫ T.κp := by
  rw [T.ΦW_comm, assoc, T.κ_pS]

protected def i₀' : W.D ⟶ T.MD where
  f r := W.pD.f r ≫ inlX (0 : W.D ⟶ Z0) r (r + 1) (down_rel_succ r) ≫ inrX T.ΦW (r + 1)
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp at h; omega
    simp [inlX_d_assoc (0 : W.D ⟶ Z0) (r' + 1 + 1) (r' + 1) r' (down_rel_succ _) (down_rel_succ _),
      W.pD.comm_assoc]

@[simp]
lemma i₀'_f (r : ℤ) : T.i₀'.f r =
    W.pD.f r ≫ inlX (0 : W.D ⟶ Z0) r (r + 1) (down_rel_succ r) ≫ inrX T.ΦW (r + 1) := rfl

protected abbrev i₁' : T.ZD ⟶ T.MD := LTheory.desuspMap (LTheory.coneMap (Compression.dualHom J (N + 1 + 1) T.pE) T.κp T.Φ_κp)

lemma i₀'_kar : W.pD ≫ T.i₀' ≫ T.pM = T.i₀' := by
  ext r
  simp [LTheory.desuspMap, LiftComplex.f_idem_assoc W.pD W.pD_idem]

lemma i₁'_kar : T.pZ ≫ T.i₁' ≫ T.pM = T.i₁' := by
  rw [← desuspMap_comp, ← desuspMap_comp, coneMap_comp, coneMap_comp]
  congr 1
  exact coneMap_eq_of_eq _ _ (by simp [dualHom_idem T.pE_idem])
    (by rw [coneMap_comp, coneMap_comp]; exact coneMap_eq_of_eq _ _ (by simp) (by simp))

lemma trace_comm : W.j ≫ T.i₀' = T.jZ ≫ T.i₁' := by
  ext r
  simp [LTheory.desuspMap]

omit [HasFiniteBiproducts V] in
lemma star_fstX_R (s k : ℤ) (h : s + k = N + 1) :
    J.star (fstX T.Φ (s + 1) s (down_rel_succ s)) ≫ T.R s k h =
      τ N k • ((T.E.XIsoOfEq (by omega : N + 1 + 1 - s = k + 1)).hom ≫ inrX T.i₀ (k + 1) ≫
        inrX T.Φ (k + 1)) := by
  simp [TriadOn.R]

lemma star_fstX_R_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (s k : ℤ) (h : Eq.{1} (HAdd.hAdd.{0, 0, 0} s k) (HAdd.hAdd.{0, 0, 0} N 1)) {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T)) (HAdd.hAdd.{0, 0, 0} k 1)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T) (HAdd.hAdd.{0, 0, 0} s 1) s (HSFormal.LTheory.down_rel_succ s))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.R.{_lu0, _lu1} T s k h) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSMul.hSMul.{0, _lu1, _lu1} (HSFormal.LTheory.TriadOn.τ N k) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) (by omega))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu1, _lu0} T) (HAdd.hAdd.{0, 0, 0} k 1)) (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T) (HAdd.hAdd.{0, 0, 0} k 1))))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_fstX_R.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasFiniteBiproducts V] in
lemma star_sndX_R (s k : ℤ) (h : s + k = N + 1) :
    J.star (sndX T.Φ (s + 1)) ≫ T.R s k h =
      (k + 1).negOnePow • (J.star (inrX T.i₀ (s + 1)) ≫
        (T.E.XIsoOfEq (by omega : s + 1 = N + 1 + 1 - k)).hom ≫
          inlX T.Φ k (k + 1) (down_rel_succ k)) +
      J.star (inlX T.i₀ s (s + 1) (down_rel_succ s)) ≫
        (W.D.XIsoOfEq (by omega : s = N + 1 - k)).hom ≫ LTheory.relTop W.δφ k ≫
          inlX T.i₀ k (k + 1) (down_rel_succ k) ≫ inrX T.Φ (k + 1) := by
  simp [TriadOn.R]

lemma star_sndX_R_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (s k : ℤ) (h : Eq.{1} (HAdd.hAdd.{0, 0, 0} s k) (HAdd.hAdd.{0, 0, 0} N 1)) {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T)) (HAdd.hAdd.{0, 0, 0} k 1)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T) (HAdd.hAdd.{0, 0, 0} s 1))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.R.{_lu0, _lu1} T s k h) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HAdd.hAdd.{_lu1, _lu1, _lu1} (HSMul.hSMul.{0, _lu1, _lu1} (HAdd.hAdd.{0, 0, 0} k 1).negOnePow (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu1, _lu0} T) (HAdd.hAdd.{0, 0, 0} s 1))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) (by omega))) (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T) k (HAdd.hAdd.{0, 0, 0} k 1) (HSFormal.LTheory.down_rel_succ k))))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu1, _lu0} T) s (HAdd.hAdd.{0, 0, 0} s 1) (HSFormal.LTheory.down_rel_succ s))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} (HSFormal.LTheory.PairData.D.{_lu1, _lu0} W) (by omega))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.relTop.{_lu1, _lu0} (HSFormal.LTheory.PairData.δφ.{_lu1, _lu0} W) k) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀.{_lu1, _lu0} T) k (HAdd.hAdd.{0, 0, 0} k 1) (HSFormal.LTheory.down_rel_succ k)) (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T) (HAdd.hAdd.{0, 0, 0} k 1))))))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_sndX_R.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma trace_cycle (s k : ℤ) (h : s + k = N + 1) :
    J.star (T.i₁'.f s) ≫ T.R s k h ≫ T.pZ.f k ≫ T.i₁'.f k =
      J.star (T.i₀'.f s) ≫ (W.D.XIsoOfEq (by omega : s = N + 1 - k)).hom ≫ LTheory.relTop W.δφ k ≫
        T.i₀'.f k := by
  have e₁ : J.star (fstX T.ΦW (s + 1) s (down_rel_succ s)) ≫ J.star (T.i₁'.f s) =
      J.star ((Compression.dualHom J (N + 1 + 1) T.pE).f s) ≫ J.star (fstX T.Φ (s + 1) s (down_rel_succ s)) := by
    rw [← J.star_comp, ← J.star_comp, desuspMap_f, coneMap_f_fstX]
  have e₂ : J.star (sndX T.ΦW (s + 1)) ≫ J.star (T.i₁'.f s) =
      J.star (T.κp.f (s + 1)) ≫ J.star (sndX T.Φ (s + 1)) := by
    rw [← J.star_comp, ← J.star_comp, desuspMap_f, coneMap_f_sndX]
  have e₃ : J.star (fstX T.ΦW (s + 1) s (down_rel_succ s)) ≫ J.star (T.i₀'.f s) = 0 := by
    rw [← J.star_comp, i₀'_f]; simp
  have e₄ : J.star (sndX T.ΦW (s + 1)) ≫ J.star (T.i₀'.f s) =
      J.star (inlX (0 : W.D ⟶ Z0) s (s + 1) (down_rel_succ s)) ≫ J.star (W.pD.f s) := by
    rw [← J.star_comp, ← J.star_comp, i₀'_f]; simp
  apply LTheory.cone.ext_star (J := J) T.ΦW (s + 1) s (down_rel_succ s)
  · rw [reassoc_of% e₁, reassoc_of% e₃, star_fstX_R_assoc]
    simp [desuspMap_f]
  · rw [reassoc_of% e₂, reassoc_of% e₄, star_sndX_R_assoc]
    simp [desuspMap_f]

variable (hE : LTheory.SupportedIn T.pE 1 (N + 1 + 1))

lemma trace_triadCycle :
    triadCycle W (T.relBdData hE) T.i₀' T.i₁' T.trace_comm = 0 := by
  ext r
  rw [triadCycle_f, zero_f, relBdData_δφ, relTop_δφZ, assoc,
    T.trace_cycle (N + 1 - r) r (by omega)]
  simp

private abbrev trace : LTheory.TriadOn W (T.relBdData hE) where
  E := T.MD
  pE := T.pM
  pE_idem := T.pM_idem
  support := T.pM_support
  i₀ := T.i₀'
  i₀_kar := T.i₀'_kar
  i₁ := T.i₁'
  i₁_kar := T.i₁'_kar
  comm := T.trace_comm
  δφ := Homotopy.ofEq (T.trace_triadCycle hE)
  δφ_kar r r' := by simp [Homotopy.ofEq]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    funext r r'
    simp [Homotopy.ofEq, LTheory.transposeHomFamily]

@[simp] lemma trace_E : (T.trace hE).E = T.MD := rfl
@[simp] lemma trace_pE : (T.trace hE).pE = T.pM := rfl
@[simp] lemma trace_i₀ : (T.trace hE).i₀ = T.i₀' := rfl
@[simp] lemma trace_i₁ : (T.trace hE).i₁ = T.i₁' := rfl

lemma trace_top (r : ℤ) : (T.trace hE).top r = 0 := by
  simp [TriadOn.top, hTop, trace, Homotopy.ofEq]

@[simp]
lemma pD_i₀' : W.pD ≫ T.i₀' = T.i₀' := kar_left W.pD_idem T.i₀'_kar

@[simp]
lemma i₀'_pM : T.i₀' ≫ T.pM = T.i₀' := kar_right T.pM_idem T.i₀'_kar

private abbrev αS : LTheory.cone (𝟙 W.D) ⟶ LTheory.cone T.i₀' := LTheory.coneMap W.pD T.i₀' (by simp)

lemma i₀'_coneFst : T.i₀' ≫ LTheory.coneFst T.ΦW ≫ Compression.dualHom J (N + 1 + 1) T.pE = 0 := by
  ext r; simp [LTheory.coneFst]

private abbrev βS : LTheory.cone T.i₀' ⟶ Compression.dualComplex J (N + 1 + 1) T.E :=
  desc T.i₀' (LTheory.coneFst T.ΦW ≫ Compression.dualHom J (N + 1 + 1) T.pE) (Homotopy.ofEq T.i₀'_coneFst)

private abbrev eMS : LTheory.cone T.i₀' ⟶ LTheory.cone T.i₀' :=
  LTheory.coneMap W.pD T.pM (comm_of_kar W.pD_idem T.pM_idem T.i₀'_kar)

lemma eKS_αS : LTheory.coneMap W.pD W.pD (by simp) ≫ T.αS = T.αS := by
  rw [coneMap_comp]; exact coneMap_eq_of_eq _ _ (by simp) (by simp)

lemma αS_eMS : T.αS ≫ T.eMS = T.αS := by
  rw [coneMap_comp]; exact coneMap_eq_of_eq _ _ (by simp) (by simp)

lemma eMS_idem : T.eMS ≫ T.eMS = T.eMS := coneMap_idem _ W.pD_idem T.pM_idem

lemma βS_eQS : T.βS ≫ Compression.dualHom J (N + 1 + 1) T.pE = T.βS := by
  have h : Compression.dualHom J (N + 1 + 1) T.pE ≫ Compression.dualHom J (N + 1 + 1) T.pE = Compression.dualHom J (N + 1 + 1) T.pE :=
    dualHom_idem T.pE_idem
  ext n
  apply ext_from_X T.i₀' (n - 1) n (down_rel_pred n)
  · simp [inlX_desc_f_assoc _ _ _ _ _ (down_rel_pred n), inlX_desc_f _ _ _ _ _ (down_rel_pred n),
      Homotopy.ofEq]
  · simp only [comp_f, inrX_desc_f_assoc, inrX_desc_f, assoc]
    rw [← comp_f, h]

lemma eMS_βS : T.eMS ≫ T.βS = T.βS ≫ Compression.dualHom J (N + 1 + 1) T.pE := by
  have h : Compression.dualHom J (N + 1 + 1) T.pE ≫ Compression.dualHom J (N + 1 + 1) T.pE = Compression.dualHom J (N + 1 + 1) T.pE :=
    dualHom_idem T.pE_idem
  have hc := coneFst_comm T.ΦW (pB := Compression.dualHom J (N + 1 + 1) T.pE)
    (pD := LTheory.coneMap W.pD (0 : Z0 ⟶ (Z0 : ChainComplex V ℤ)) (by simp)) T.ΦW_comm
  ext n
  apply ext_from_X T.i₀' (n - 1) n (down_rel_pred n)
  · simp [inlX_desc_f_assoc _ _ _ _ _ (down_rel_pred n), inlX_desc_f _ _ _ _ _ (down_rel_pred n),
      Homotopy.ofEq]
  · simp only [comp_f, inrX_desc_f_assoc, inrX_desc_f, assoc, inrX_coneMap_f_assoc]
    have := congrArg (fun f ↦ f.f n) hc
    simp only [comp_f] at this
    rw [reassoc_of% this, ← comp_f, h]

omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] in
@[simp]
lemma pE_idem_f (k : ℤ) : T.pE.f k ≫ T.pE.f k = T.pE.f k := by rw [← comp_f, T.pE_idem]

@[simp] lemma pE_idem_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) k) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) k) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) k) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) k) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.pE_idem_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] in
@[simp]
lemma star_pE_f_idem (k : ℤ) : J.star (T.pE.f k) ≫ J.star (T.pE.f k) = J.star (T.pE.f k) := by
  rw [← J.star_comp, ← comp_f, T.pE_idem]

@[simp] lemma star_pE_f_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.E.{_lu1, _lu0} T) k) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) k)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) k)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_pE_f_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private def tS₀ (n : ℤ) : (LTheory.cone T.i₀').X n ⟶ (LTheory.cone (𝟙 W.D)).X n :=
  fstX T.i₀' n (n - 1) (down_rel_pred n) ≫ inlX (𝟙 W.D) (n - 1) n (down_rel_pred n) +
    sndX T.i₀' n ≫ sndX T.ΦW (n + 1) ≫ fstX (0 : W.D ⟶ Z0) (n + 1) n (down_rel_succ n) ≫
      inrX (𝟙 W.D) n

private def sS₀ (n : ℤ) : (Compression.dualComplex J (N + 1 + 1) T.E).X n ⟶ (LTheory.cone T.i₀').X n :=
  inlX T.ΦW n (n + 1) (down_rel_succ n) ≫ inrX T.i₀' n

lemma αS_tS₀ (n : ℤ) : T.αS.f n ≫ T.tS₀ n ≫ (LTheory.coneMap W.pD W.pD (by simp) :
    LTheory.cone (𝟙 W.D) ⟶ LTheory.cone (𝟙 W.D)).f n = (LTheory.coneMap W.pD W.pD (by simp) :
    LTheory.cone (𝟙 W.D) ⟶ LTheory.cone (𝟙 W.D)).f n := by
  apply ext_from_X (𝟙 W.D) (n - 1) n (down_rel_pred n) <;>
    simp [tS₀, LiftComplex.f_idem_assoc W.pD W.pD_idem]

lemma sS₀_βS (n : ℤ) : T.sS₀ n ≫ T.βS.f n = (Compression.dualHom J (N + 1 + 1) T.pE).f n := by
  simp [sS₀, LTheory.coneFst]

lemma tS₀_sS₀_total (n : ℤ) : (T.tS₀ n ≫ T.αS.f n + T.βS.f n ≫ T.sS₀ n) ≫ T.eMS.f n =
    T.eMS.f n := by
  apply ext_from_X T.i₀' (n - 1) n (down_rel_pred n)
  · simp [tS₀, sS₀, inlX_desc_f_assoc _ _ _ _ _ (down_rel_pred n), Homotopy.ofEq,
      LiftComplex.f_idem_assoc W.pD W.pD_idem]
  · apply ext_from_X T.ΦW n (n + 1) (down_rel_succ n)
    · simp [tS₀, sS₀, LTheory.coneFst, star_pE_f_idem_assoc]
    · apply ext_from_X (0 : W.D ⟶ Z0) n (n + 1) (down_rel_succ n)
      · simp [tS₀, sS₀, LTheory.coneFst]
      · exact (isZero_zero V).eq_of_src _ _

lemma eMS_βS' : T.eMS ≫ T.βS = T.βS := by rw [T.eMS_βS, T.βS_eQS]

private def splitS : LTheory.KarSplit (LTheory.coneMap W.pD W.pD (by simp) : LTheory.cone (𝟙 W.D) ⟶ LTheory.cone (𝟙 W.D)) T.eMS
    (Compression.dualHom J (N + 1 + 1) T.pE) T.αS T.βS where
  t n := T.eMS.f n ≫ T.tS₀ n ≫ (LTheory.coneMap W.pD W.pD (by simp) : LTheory.cone (𝟙 W.D) ⟶ LTheory.cone (𝟙 W.D)).f n
  s n := (Compression.dualHom J (N + 1 + 1) T.pE).f n ≫ T.sS₀ n ≫ T.eMS.f n
  t_kar n := by
    have h₁ := congrArg (fun f ↦ f.f n) T.eMS_idem
    have h₂ := congrArg (fun f ↦ f.f n) (coneMap_idem
      (by simp : W.pD ≫ 𝟙 W.D = 𝟙 W.D ≫ W.pD) W.pD_idem W.pD_idem)
    simp only [comp_f] at h₁ h₂
    simp only [assoc, h₂, reassoc_of% h₁]
  s_kar n := by
    have h₁ := congrArg (fun f ↦ f.f n) T.eMS_idem
    have h₂ := congrArg (fun f ↦ f.f n) (dualHom_idem (J := J) (N := N + 1 + 1) T.pE_idem)
    simp only [comp_f] at h₁ h₂
    simp only [assoc, h₁, reassoc_of% h₂]
  it n := by
    have h := congrArg (fun f ↦ f.f n) T.αS_eMS
    simp only [comp_f] at h
    rw [reassoc_of% h, αS_tS₀]
  sq n := by
    have h := congrArg (fun f ↦ f.f n) T.eMS_βS'
    have h₂ := congrArg (fun f ↦ f.f n) (dualHom_idem (J := J) (N := N + 1 + 1) T.pE_idem)
    simp only [comp_f] at h h₂
    rw [assoc, assoc, h, sS₀_βS, h₂]
  total n := by
    have h₁ := congrArg (fun f ↦ f.f n) T.eKS_αS
    have h₂ := congrArg (fun f ↦ f.f n) T.αS_eMS
    have h₃ := congrArg (fun f ↦ f.f n) T.βS_eQS
    have h₄ := congrArg (fun f ↦ f.f n) T.eMS_βS'
    have h₅ := congrArg (fun f ↦ f.f n) T.eMS_idem
    simp only [comp_f] at h₁ h₂ h₃ h₄ h₅
    have e := T.tS₀_sS₀_total n
    calc (T.eMS.f n ≫ T.tS₀ n ≫ (LTheory.coneMap W.pD W.pD (by simp) :
          LTheory.cone (𝟙 W.D) ⟶ LTheory.cone (𝟙 W.D)).f n) ≫ T.αS.f n +
        T.βS.f n ≫ (Compression.dualHom J (N + 1 + 1) T.pE).f n ≫ T.sS₀ n ≫ T.eMS.f n =
        T.eMS.f n ≫ T.tS₀ n ≫ T.αS.f n + T.βS.f n ≫ T.sS₀ n ≫ T.eMS.f n := by
          rw [assoc, assoc, h₁, ← assoc (T.βS.f n), h₃]
      _ = T.eMS.f n ≫ (T.tS₀ n ≫ T.αS.f n + T.βS.f n ≫ T.sS₀ n) ≫ T.eMS.f n := by
          simp only [comp_add, add_comp, assoc, h₂, reassoc_of% h₄]
      _ = T.eMS.f n := by rw [e, h₅]

lemma isKarEquiv_βS : LTheory.IsKarEquiv T.eMS (Compression.dualHom J (N + 1 + 1) T.pE) T.βS :=
  T.splitS.isKarEquiv_q (coneMap_idem _ W.pD_idem W.pD_idem) T.eMS_idem
    (dualHom_idem T.pE_idem) (by rw [T.eKS_αS, T.αS_eMS]) (by rw [T.eMS_βS])
    T.eKS_αS T.βS_eQS W.coneSelfContr

protected def ιT (n k : ℤ) (h : n = k + 1) : T.E.X n ⟶ (LTheory.cone T.i₁').X n :=
  T.pE.f n ≫ (T.E.XIsoOfEq h).hom ≫ inrX T.i₀ (k + 1) ≫ inrX T.Φ (k + 1) ≫
    inlX T.i₁' k n (by simp; omega)

lemma ιT_eq (n k k' : ℤ) (h : n = k + 1) (h' : n = k' + 1) : T.ιT n k h = T.ιT n k' h' := by
  obtain rfl : k = k' := by omega
  rfl

protected def iT : T.E ⟶ LTheory.cone T.i₁' where
  f n := T.ιT n (n - 1) (by omega)
  comm' n n' h := by
    obtain rfl : n = n' + 1 := by simp at h; omega
    rw [T.ιT_eq (n' + 1) (n' + 1 - 1) n' (by omega) rfl]
    simp only [TriadOn.ιT, assoc, homotopyCofiber_d, inlX_d T.i₁' (n' + 1) n' (n' - 1) (by simp)
      (by simp), comp_add, desusp_d, neg_comp, neg_neg, desuspMap_f]
    simp [inrX_d_assoc, T.pE.comm_assoc, XIsoOfEq_rfl]
    rw [XIsoOfEq_hom_naturality_assoc T.pE, d_comp_XIsoOfEq_hom_assoc]

lemma iT_f (n : ℤ) : T.iT.f n = T.ιT n (n - 1) (by omega) := rfl

@[simp]
lemma pZ_i₁' : T.pZ ≫ T.i₁' = T.i₁' := kar_left T.pZ_idem T.i₁'_kar

@[simp]
lemma i₁'_pM : T.i₁' ≫ T.pM = T.i₁' := kar_right T.pM_idem T.i₁'_kar

private abbrev qT : LTheory.cone T.i₁' ⟶ LTheory.cone (𝟙 T.MD) := LTheory.coneMap T.i₁' T.pM (by simp)

protected abbrev eMT : LTheory.cone T.i₁' ⟶ LTheory.cone T.i₁' :=
  LTheory.coneMap T.pZ T.pM (comm_of_kar T.pZ_idem T.pM_idem T.i₁'_kar)

private abbrev eQT : LTheory.cone (𝟙 T.MD) ⟶ LTheory.cone (𝟙 T.MD) := LTheory.coneMap T.pM T.pM (by simp)

lemma eMT_idem : T.eMT ≫ T.eMT = T.eMT := coneMap_idem _ T.pZ_idem T.pM_idem

lemma eQT_idem : T.eQT ≫ T.eQT = T.eQT := coneMap_idem _ T.pM_idem T.pM_idem

lemma eMT_qT : T.eMT ≫ T.qT = T.qT := by
  rw [coneMap_comp]; exact coneMap_eq_of_eq _ _ (by simp) (by simp [T.pM_idem])

lemma qT_eQT : T.qT ≫ T.eQT = T.qT := by
  rw [coneMap_comp]; exact coneMap_eq_of_eq _ _ (by simp) (by simp [T.pM_idem])

lemma pE_iT : T.pE ≫ T.iT = T.iT := by
  ext n; simp [iT_f, TriadOn.ιT]

lemma iT_eMT : T.iT ≫ T.eMT = T.iT := by
  ext n
  simp [iT_f, TriadOn.ιT, desuspMap_f, XIsoOfEq_hom_naturality_assoc T.pE]

private def eQT_contr : Homotopy T.eQT 0 :=
  LTheory.homotopyCongr (LTheory.coneNullHomotopy (j := 𝟙 T.MD) (j' := 𝟙 T.MD) T.pM)
    (coneMap_eq_of_eq _ _ (by simp) (by simp)) rfl

private def σT (k : ℤ) : T.MD.X k ⟶ T.ZD.X k :=
  fstX T.ΦW (k + 1) k (down_rel_succ k) ≫ inlX T.Φ k (k + 1) (down_rel_succ k) +
    sndX T.ΦW (k + 1) ≫ fstX (0 : W.D ⟶ Z0) (k + 1) k (down_rel_succ k) ≫
      inlX T.i₀ k (k + 1) (down_rel_succ k) ≫ inrX T.Φ (k + 1)

lemma σT_i₁' (k : ℤ) : T.σT k ≫ T.i₁'.f k = T.pM.f k := by
  apply ext_from_X T.ΦW k (k + 1) (down_rel_succ k)
  · simp [σT, desuspMap_f]
  · apply ext_from_X (0 : W.D ⟶ Z0) k (k + 1) (down_rel_succ k)
    · simp [σT, desuspMap_f]
    · exact (isZero_zero V).eq_of_src _ _

private def tT₀ (n : ℤ) : (LTheory.cone T.i₁').X n ⟶ T.E.X n :=
  fstX T.i₁' n (n - 1) (down_rel_pred n) ≫ sndX T.Φ (n - 1 + 1) ≫ sndX T.i₀ (n - 1 + 1) ≫
    (T.E.XIsoOfEq (by omega : n - 1 + 1 = n)).hom

private def sT₀ (n : ℤ) : (LTheory.cone (𝟙 T.MD)).X n ⟶ (LTheory.cone T.i₁').X n :=
  fstX (𝟙 T.MD) n (n - 1) (down_rel_pred n) ≫ T.σT (n - 1) ≫
      inlX T.i₁' (n - 1) n (down_rel_pred n) +
    sndX (𝟙 T.MD) n ≫ inrX T.i₁' n

lemma iT_tT₀ (n : ℤ) : T.iT.f n ≫ T.tT₀ n ≫ T.pE.f n = T.pE.f n := by
  simp [iT_f, TriadOn.ιT, tT₀, XIsoOfEq_hom_naturality_assoc T.pE]

lemma sT₀_qT (n : ℤ) : T.sT₀ n ≫ T.qT.f n = T.eQT.f n := by
  apply ext_from_X (𝟙 T.MD) (n - 1) n (down_rel_pred n)
  · have h := T.σT_i₁' (n - 1)
    simp only [desuspMap_f] at h
    simp [sT₀, reassoc_of% h]
  · simp [sT₀]

lemma tT₀_sT₀_total (n : ℤ) : (T.tT₀ n ≫ T.iT.f n + T.qT.f n ≫ T.sT₀ n) ≫ T.eMT.f n =
    T.eMT.f n := by
  apply ext_from_X T.i₁' (n - 1) n (down_rel_pred n)
  · apply ext_from_X T.Φ (n - 1) (n - 1 + 1) (down_rel_succ (n - 1))
    · simp [tT₀, sT₀, σT, iT_f, TriadOn.ιT, desuspMap_f]
    · apply ext_from_X T.i₀ (n - 1) (n - 1 + 1) (down_rel_succ (n - 1))
      · simp [tT₀, sT₀, σT, iT_f, TriadOn.ιT, desuspMap_f]
      · simp [tT₀, sT₀, σT, iT_f, TriadOn.ιT, desuspMap_f]
  · have h := congrArg (fun f ↦ f.f n) T.pM_idem
    simp only [comp_f, desuspMap_f] at h
    simp [tT₀, sT₀, σT, iT_f, TriadOn.ιT, desuspMap_f, reassoc_of% h]

private def splitT : LTheory.KarSplit T.pE T.eMT T.eQT T.iT T.qT where
  t n := T.eMT.f n ≫ T.tT₀ n ≫ T.pE.f n
  s n := T.eQT.f n ≫ T.sT₀ n ≫ T.eMT.f n
  t_kar n := by
    have h₁ := congrArg (fun f ↦ f.f n) T.eMT_idem
    simp only [comp_f] at h₁
    simp only [assoc, T.pE_idem_f, reassoc_of% h₁]
  s_kar n := by
    have h₁ := congrArg (fun f ↦ f.f n) T.eMT_idem
    have h₂ := congrArg (fun f ↦ f.f n) T.eQT_idem
    simp only [comp_f] at h₁ h₂
    simp only [assoc, h₁, reassoc_of% h₂]
  it n := by
    have h := congrArg (fun f ↦ f.f n) T.iT_eMT
    simp only [comp_f] at h
    rw [reassoc_of% h, iT_tT₀]
  sq n := by
    have h := congrArg (fun f ↦ f.f n) T.eMT_qT
    have h₂ := congrArg (fun f ↦ f.f n) T.eQT_idem
    simp only [comp_f] at h h₂
    rw [assoc, assoc, h, sT₀_qT, h₂]
  total n := by
    have h₁ := congrArg (fun f ↦ f.f n) T.pE_iT
    have h₂ := congrArg (fun f ↦ f.f n) T.iT_eMT
    have h₃ := congrArg (fun f ↦ f.f n) T.qT_eQT
    have h₄ := congrArg (fun f ↦ f.f n) T.eMT_qT
    have h₅ := congrArg (fun f ↦ f.f n) T.eMT_idem
    simp only [comp_f] at h₁ h₂ h₃ h₄ h₅
    have e := T.tT₀_sT₀_total n
    calc (T.eMT.f n ≫ T.tT₀ n ≫ T.pE.f n) ≫ T.iT.f n +
        T.qT.f n ≫ T.eQT.f n ≫ T.sT₀ n ≫ T.eMT.f n =
        T.eMT.f n ≫ T.tT₀ n ≫ T.iT.f n + T.qT.f n ≫ T.sT₀ n ≫ T.eMT.f n := by
          rw [assoc, assoc, h₁, ← assoc (T.qT.f n), h₃]
      _ = T.eMT.f n ≫ (T.tT₀ n ≫ T.iT.f n + T.qT.f n ≫ T.sT₀ n) ≫ T.eMT.f n := by
          simp only [comp_add, add_comp, assoc, h₂, reassoc_of% h₄]
      _ = T.eMT.f n := by rw [e, h₅]

lemma isKarEquiv_iT : LTheory.IsKarEquiv T.pE T.eMT T.iT :=
  T.splitT.isKarEquiv_i T.pE_idem T.eMT_idem T.eQT_idem (by rw [T.pE_iT, T.iT_eMT])
    (by rw [T.eMT_qT, T.qT_eQT]) T.pE_iT T.qT_eQT T.eQT_contr

@[simp]
lemma inlX_βS (k' k : ℤ) (h : (ComplexShape.down ℤ).Rel k k') :
    inlX T.i₀' k' k h ≫ T.βS.f k = 0 := by
  simp [inlX_desc_f _ _ _ _ _ h, Homotopy.ofEq]

@[simp]
lemma inrX_βS (k : ℤ) : inrX T.i₀' k ≫ T.βS.f k =
    fstX T.ΦW (k + 1) k (down_rel_succ k) ≫ (Compression.dualHom J (N + 1 + 1) T.pE).f k := by
  simp [LTheory.coneFst]

@[simp]
lemma star_βS_star_inlX (k' k : ℤ) (h : (ComplexShape.down ℤ).Rel k k') :
    J.star (T.βS.f k) ≫ J.star (inlX T.i₀' k' k h) = 0 := by
  rw [← J.star_comp, inlX_βS, J.star_zero]

@[simp] lemma star_βS_star_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (k' k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k k') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.PairData.D.{_lu1, _lu0} W) k') Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.βS.{_lu0, _lu1} T) k)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀'.{_lu0, _lu1} T) k' k h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_βS_star_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_βS_star_inrX (k : ℤ) : J.star (T.βS.f k) ≫ J.star (inrX T.i₀' k) =
    T.pE.f (N + 1 + 1 - k) ≫ J.star (fstX T.ΦW (k + 1) k (down_rel_succ k)) := by
  rw [← J.star_comp, inrX_βS, J.star_comp, dualHom_f, J.star_star]

@[simp] lemma star_βS_star_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.ΦW.{_lu0, _lu1} T)) (HAdd.hAdd.{0, 0, 0} k 1)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.βS.{_lu0, _lu1} T) k)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.i₀'.{_lu0, _lu1} T) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.pE.{_lu1, _lu0} T) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) 1) k)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} (HSFormal.LTheory.TriadOn.ΦW.{_lu0, _lu1} T) (HAdd.hAdd.{0, 0, 0} k 1) k (HSFormal.LTheory.down_rel_succ k))) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.star_βS_star_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fstX_star_i₁' (k : ℤ) : J.star (fstX T.ΦW (k + 1) k (down_rel_succ k)) ≫
    J.star (T.i₁'.f k) = J.star (J.star (T.pE.f (N + 1 + 1 - k))) ≫
      J.star (fstX T.Φ (k + 1) k (down_rel_succ k)) := by
  rw [← J.star_comp, ← J.star_comp, desuspMap_f, coneMap_f_fstX, dualHom_f]

private abbrev lT : Compression.dualComplex J (N + 1 + 1) (Compression.dualComplex J (N + 1 + 1) T.E) ⟶ T.E :=
  -((LTheory.bidual J (N + 1 + 1) T.E).hom ≫ T.pE)

lemma trace_square : Compression.dualHom J (N + 1 + 1) T.βS ≫ (T.trace hE).Ψ = T.lT ≫ T.iT := by
  ext r
  apply ext_to_X T.i₁' r (r - 1) (down_rel_pred r)
  · simp [Ψ_f, ΨF, iT_f, TriadOn.ιT, trace_top]
    rw [relTop_δφZ]
    erw [R_cast_assoc (h := by omega)]
    rw [star_fstX_R_assoc]
    simp only [desuspMap_f, Linear.units_smul_comp, assoc, Linear.comp_units_smul]
    rw [← reassoc_of% (f_comp_eqToHom T.pE (sub_sub_cancel (N + 1 + 1) r))]
    simp only [XIsoOfEq, eqToIso.hom, eqToHom_trans_assoc, ← Units.neg_smul]
    congr 1
    · simp only [τ]
      (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg, ← Int.negOnePow_one]; (try rw [← Int.negOnePow_zero]); rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
    · simp only [inrX_coneMap_f, inrX_coneMap_f_assoc]
      rw [← reassoc_of% (f_comp_eqToHom T.pE
        (show N + 1 + 1 - (N + 1 + 1 - r) = r - 1 + 1 by omega)), T.pE_idem_f_assoc]
  · simp [Ψ_f, ΨF, iT_f, TriadOn.ιT, trace_top]

omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] in
lemma isKarEquiv_lT :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1 + 1) (Compression.dualHom J (N + 1 + 1) T.pE)) T.pE T.lT :=
  ((isKarEquiv_bidual T.pE_idem).comp (LTheory.KarHtpyEquiv.refl T.pE_idem).isKarEquiv
    (dualHom_idem (dualHom_idem T.pE_idem)) T.pE_idem T.pE_idem).neg

theorem trace_isPoincareTop : (T.trace hE).IsPoincareTop := by
  have h₁ : LTheory.IsKarEquiv (Compression.dualHom J (N + 1 + 1) (Compression.dualHom J (N + 1 + 1) T.pE))
      (Compression.dualHom J (N + 1 + 1) T.eMS) (Compression.dualHom J (N + 1 + 1) T.βS) := T.isKarEquiv_βS.dualHom
  have h₂ := T.isKarEquiv_lT.comp T.isKarEquiv_iT (dualHom_idem (dualHom_idem T.pE_idem))
    T.pE_idem T.eMT_idem
  rw [← T.trace_square hE] at h₂
  have hβ : T.eMS ≫ T.βS ≫ Compression.dualHom J (N + 1 + 1) T.pE = T.βS := by
    rw [T.βS_eQS, T.eMS_βS']
  exact LTheory.IsKarEquiv.of_comp_left h₁ (dualHom_kar hβ) h₂ (T.trace hE).Ψ_kar
    (dualHom_idem (dualHom_idem T.pE_idem)) (dualHom_idem T.eMS_idem) T.eMT_idem

theorem trace_isPoincare (hW : W.IsPoincare) : (T.trace hE).IsPoincare :=
  ⟨hW, T.relBdData_isPoincare hW hE, T.trace_isPoincareTop hE⟩

theorem relCobordant_relBd (hW : W.IsPoincare) :
    (W.toPairOn hW).RelCobordant (T.relBd hW hE) :=
  ⟨T.trace hE, T.trace_isPoincareTop hE⟩

end TriadOn

end Trace

section BotTrunc

variable {K : ChainComplex V ℤ} (p : K ⟶ K) (s : K.X 0 ⟶ K.X 1)

private def botFam' (i j : ℤ) (_ : (ComplexShape.down ℤ).Rel j i) : K.X i ⟶ K.X j :=
  if h : i = 0 then (K.XIsoOfEq h).hom ≫ (-s) ≫
    (K.XIsoOfEq (by simp at *; omega : (1 : ℤ) = j)).hom else 0

omit [HasBinaryBiproducts V] in
lemma botFam'_zero : botFam' s 0 1 (by simp) = -s := by simp [botFam']

omit [HasBinaryBiproducts V] in
lemma botFam'_ne {i j : ℤ} (h : (ComplexShape.down ℤ).Rel j i) (hi : i ≠ 0) :
    botFam' s i j h = 0 := by simp [botFam', hi]

private abbrev botX' : K ⟶ K := Homotopy.nullHomotopicMap' (botFam' s) + p

private def botHomotopy' : Homotopy (botX' p s) p :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy' (botFam' s)).add (Homotopy.refl p)) rfl (zero_add _)

omit [HasBinaryBiproducts V] in
lemma botX'_f_zero (hsd : s ≫ K.d 1 0 = p.f 0) : (botX' p s).f 0 = 0 := by
  rw [botX', add_f_apply, Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℤ).Rel 1 0 by simp)
    (show (ComplexShape.down ℤ).Rel 0 (-1) by simp), botFam'_ne s _ (by omega : (-1 : ℤ) ≠ 0),
    botFam'_zero, comp_zero, zero_add, neg_comp, hsd, neg_add_cancel]

omit [HasBinaryBiproducts V] in
lemma botX'_f_neg (hneg : ∀ k, k < 0 → p.f k = 0) {k : ℤ} (hk : k < 0) : (botX' p s).f k = 0 := by
  rw [botX', add_f_apply, Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℤ).Rel (k + 1) k by
    simp) (show (ComplexShape.down ℤ).Rel k (k - 1) by simp), botFam'_ne s _ (by omega),
    botFam'_ne s _ (by omega), hneg k hk]
  simp

omit [HasBinaryBiproducts V] in
lemma botHomotopy'_kar (hs : p.f 0 ≫ s ≫ p.f 1 = s) (i j : ℤ) :
    p.f i ≫ (botHomotopy' p s).hom i j ≫ p.f j = (botHomotopy' p s).hom i j := by
  have e : (botHomotopy' p s).hom i j = if h : i + 1 = j then botFam' s i j h else 0 := by
    by_cases h : i + 1 = j <;> simp [botHomotopy', Homotopy.nullHomotopy'_hom, h]
  rw [e]
  split_ifs with h
  · by_cases hi : i = 0
    · subst hi
      obtain rfl : j = 1 := by omega
      rw [botFam'_zero, neg_comp, comp_neg, hs]
    · rw [botFam'_ne s h hi]; simp
  · simp

omit [HasBinaryBiproducts V] in

theorem exists_truncBot (hp : p ≫ p = p) (hneg : ∀ k, k < 0 → p.f k = 0)
    (hs : p.f 0 ≫ s ≫ p.f 1 = s) (hsd : s ≫ K.d 1 0 = p.f 0) :
    ∃ q : LTheory.desusp K ⟶ LTheory.desusp K, q ≫ q = q ∧ (∀ r, r < 0 → q.f r = 0) ∧ q ≫ LTheory.desuspMap p = q ∧
      Nonempty (LTheory.KarHtpyEquiv (LTheory.desuspMap p) q) := by
  let H : Homotopy (LTheory.desuspMap (botX' p s)) (LTheory.desuspMap p) := LTheory.desuspHomotopy (botHomotopy' p s)
  have hp' : LTheory.desuspMap p ≫ LTheory.desuspMap p = LTheory.desuspMap p := by rw [← desuspMap_comp, hp]
  have hH : ∀ i j, (LTheory.desuspMap p).f i ≫ H.hom i j ≫ (LTheory.desuspMap p).f j = H.hom i j := fun i j ↦ by
    show p.f (i + 1) ≫ (-(botHomotopy' p s).hom (i + 1) (j + 1)) ≫ p.f (j + 1) =
      -(botHomotopy' p s).hom (i + 1) (j + 1)
    rw [neg_comp, comp_neg, botHomotopy'_kar p s hs]
  have hx : ∀ r, r < 0 → (LTheory.desuspMap (botX' p s)).f r = 0 := fun r hr ↦ by
    show (botX' p s).f (r + 1) = 0
    rcases lt_or_eq_of_le (show r + 1 ≤ 0 by omega) with h | h
    · exact botX'_f_neg p s hneg h
    · rw [h]; exact botX'_f_zero p s hsd
  exact ⟨LTheory.truncLo H 0, truncLo_idem hp' hH hx, fun r hr ↦ truncLo_f_below H (hx r hr) hr,
    truncLo_comp_p hp' hH hx, ⟨LTheory.truncLoEquiv hp' hH hx⟩⟩

end BotTrunc

protected structure RelRawPair (P : LTheory.SymPoincare J N) where
  D : ChainComplex V ℤ
  pD : D ⟶ D
  pD_idem : pD ≫ pD = pD
  j : P.C ⟶ D
  j_kar : P.p ≫ j ≫ pD = j
  δφ : Homotopy (Compression.dualHom J N j ≫ P.φ ≫ j) 0
  δφ_kar : ∀ r r', (Compression.dualHom J N pD).f r ≫ δφ.hom r r' ≫ pD.f r' = δφ.hom r r'
  symm : LTheory.IsSymmHomotopy J N δφ
  poincare : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap P.p pD (comm_of_kar P.p_idem pD_idem j_kar)))
    pD (LTheory.relDuality δφ)

namespace RelRawPair

variable {P : LTheory.SymPoincare J N} (X : LTheory.RelRawPair P)

protected abbrev toPairOn (hs : LTheory.SupportedIn X.pD 0 (N + 1)) : LTheory.PairOn P :=
  ⟨X.D, X.pD, X.pD_idem, hs, X.j, X.j_kar, X.δφ, X.δφ_kar, X.symm, X.poincare⟩

@[simp] lemma toPairOn_D.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.PairOn.D.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.toPairOn.{_lu0, _lu1} X hs)) (HSFormal.LTheory.RelRawPair.D.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma toPairOn_j.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.PairOn.j.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.toPairOn.{_lu0, _lu1} X hs)) (HSFormal.LTheory.RelRawPair.j.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma toPairOn_pD.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.PairOn.pD.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.toPairOn.{_lu0, _lu1} X hs)) (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma toPairOn_δφ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.PairOn.δφ.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.toPairOn.{_lu0, _lu1} X hs)) (HSFormal.LTheory.RelRawPair.δφ.{_lu0, _lu1} X) := by intros; rfl
lemma j_comp_pD : X.j ≫ X.pD = X.j := kar_right X.pD_idem X.j_kar

lemma p_comp_j : P.p ≫ X.j = X.j := kar_left P.p_idem X.j_kar

variable {D' : ChainComplex V ℤ} {pD' : D' ⟶ D'} (e : LTheory.KarHtpyEquiv X.pD pD')

private def transportDδφ : Homotopy (Compression.dualHom J N (X.j ≫ e.f) ≫ P.φ ≫ X.j ≫ e.f) 0 :=
  LTheory.homotopyCongr ((X.δφ.compRight e.f).compLeft (Compression.dualHom J N e.f)) (by simp) (by simp)

lemma transportDδφ_hom (r r' : ℤ) : (X.transportDδφ e).hom r r' =
    (Compression.dualHom J N e.f).f r ≫ X.δφ.hom r r' ≫ e.f.f r' := rfl

lemma relDuality_transportDδφ (hc : P.p ≫ X.j ≫ e.f = X.j ≫ e.f) :
    LTheory.relDuality (X.transportDδφ e) =
      Compression.dualHom J (N + 1) (LTheory.coneMap P.p e.f hc) ≫ LTheory.relDuality X.δφ ≫ e.f := by
  ext r
  have hφ : J.star (P.p.f (N - r)) ≫ P.φ.f r = P.φ.f r := by
    rw [← dualHom_f, ← comp_f, P.dualHom_p_comp_φ]
  simp [star_coneMap_f hc _ _ (down_rel_sub N r), LTheory.relTop, transportDδφ_hom, reassoc_of% hφ,
    add_comm, star_f_XIsoOfEq_assoc]

lemma supportedIn_coneIdem (hs : LTheory.SupportedIn X.pD 0 (N + 1 + 1)) :
    LTheory.SupportedIn (Compression.dualHom J (N + 1) (LTheory.coneMap P.p X.pD (comm_of_kar P.p_idem X.pD_idem X.j_kar)))
      (-1) (N + 1) := by
  intro r hr
  rw [dualHom_f, coneMap_f _ (N + 1 - r) (N - r) (down_rel_sub N r)]
  simp [P.support (N - r) (by omega), hs (N + 1 - r) (by omega)]

variable [HasFiniteBiproducts V]

protected abbrev transportD (hpD' : pD' ≫ pD' = pD') : LTheory.RelRawPair P where
  D := D'
  pD := pD'
  pD_idem := hpD'
  j := X.j ≫ e.f
  j_kar := by simp [reassoc_of% X.p_comp_j]
  δφ := X.transportDδφ e
  δφ_kar r r' := by
    have h₁ : (Compression.dualHom J N pD').f r ≫ (Compression.dualHom J N e.f).f r = (Compression.dualHom J N e.f).f r := by
      rw [← comp_f, ← dualHom_comp, e.fp]
    have h₂ : e.f.f r' ≫ pD'.f r' = e.f.f r' := by rw [← comp_f, e.fp]
    simp only [transportDδφ_hom, assoc, h₂, reassoc_of% h₁]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    have e₁ : (X.transportDδφ e).hom =
        fun r r' ↦ (Compression.dualHom J N e.f).f r ≫ X.δφ.hom r r' ≫ e.f.f r' := rfl
    rw [e₁, transposeHomFamily_conj', transposeHomFamily_eq X.symm]
  poincare := by
    have hc : P.p ≫ X.j ≫ e.f = X.j ≫ e.f := by simp [reassoc_of% X.p_comp_j]
    rw [relDuality_transportDδφ X e hc]
    have hC := isKarEquiv_coneMap P.p_idem X.pD_idem P.p_idem hpD' X.j_kar
      (j' := X.j ≫ e.f) (by simp [reassoc_of% X.p_comp_j]) (by simp) e.f_kar hc
      (LTheory.KarHtpyEquiv.refl P.p_idem).isKarEquiv e.isKarEquiv
    exact hC.dualHom.comp (X.poincare.comp e.isKarEquiv
      (dualHom_idem (coneMap_idem _ P.p_idem X.pD_idem)) X.pD_idem hpD')
      (dualHom_idem (coneMap_idem _ P.p_idem hpD'))
      (dualHom_idem (coneMap_idem _ P.p_idem X.pD_idem)) hpD'

@[simp] lemma transportD_D.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) {D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {pD' : Quiver.Hom.{_lu1, max _lu0 _lu1} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hpD' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} pD' pD') pD'), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.RelRawPair.D.{_lu0, _lu1} (HSFormal.LTheory.RelRawPair.transportD.{_lu0, _lu1} X e hpD')) D' := by intros; rfl
@[simp] lemma transportD_j.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) {D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {pD' : Quiver.Hom.{_lu1, max _lu0 _lu1} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hpD' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} pD' pD') pD'), Eq.{_lu1 + 1} (HSFormal.LTheory.RelRawPair.j.{_lu0, _lu1} (HSFormal.LTheory.RelRawPair.transportD.{_lu0, _lu1} X e hpD')) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RelRawPair.j.{_lu0, _lu1} X) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e)) := by intros; rfl
@[simp] lemma transportD_pD.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) {D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {pD' : Quiver.Hom.{_lu1, max _lu0 _lu1} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hpD' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} pD' pD') pD'), Eq.{_lu1 + 1} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} (HSFormal.LTheory.RelRawPair.transportD.{_lu0, _lu1} X e hpD')) pD' := by intros; rfl
@[simp] lemma transportD_δφ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} (X : HSFormal.LTheory.RelRawPair.{_lu0, _lu1} P) {D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {pD' : Quiver.Hom.{_lu1, max _lu0 _lu1} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hpD' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} pD' pD') pD'), Eq.{_lu1 + 1} (HSFormal.LTheory.RelRawPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.RelRawPair.transportD.{_lu0, _lu1} X e hpD')) (HSFormal.LTheory.RelRawPair.transportDδφ.{_lu0, _lu1} X e) := by intros; rfl
private def ΨEquiv : LTheory.KarHtpyEquiv
    (Compression.dualHom J (N + 1) (LTheory.coneMap P.p X.pD (comm_of_kar P.p_idem X.pD_idem X.j_kar))) X.pD :=
  LTheory.KarHtpyEquiv.ofIsKarEquiv X.poincare
    (relDuality_kar X.δφ X.pD_idem _ X.j_comp_pD P.dualHom_p_comp_φ X.δφ_kar)
    (dualHom_idem (coneMap_idem _ P.p_idem X.pD_idem)) X.pD_idem

protected abbrev truncTopIdem (hs : LTheory.SupportedIn X.pD 0 (N + 1 + 1)) : X.D ⟶ X.D :=
  X.ΨEquiv.truncIdem X.pD_idem (-1) (N + 1) (X.supportedIn_coneIdem hs)

omit [HasFiniteBiproducts V] in
lemma truncTopIdem_idem (hs : LTheory.SupportedIn X.pD 0 (N + 1 + 1)) :
    X.truncTopIdem hs ≫ X.truncTopIdem hs = X.truncTopIdem hs :=
  X.ΨEquiv.truncIdem_idem X.pD_idem _ _ _

omit [HasFiniteBiproducts V] in
lemma supportedIn_truncTopIdem (hs : LTheory.SupportedIn X.pD 0 (N + 1 + 1)) :
    LTheory.SupportedIn (X.truncTopIdem hs) 0 (N + 1) := by
  intro r hr
  rcases hr with hr | hr
  · show (X.ΨEquiv.truncIdem X.pD_idem (-1) (N + 1) (X.supportedIn_coneIdem hs)).f r = 0
    rw [← X.ΨEquiv.p_comp_truncIdem X.pD_idem (-1) (N + 1) (X.supportedIn_coneIdem hs), comp_f,
      hs r (Or.inl hr), zero_comp]
  · exact X.ΨEquiv.supportedIn_truncIdem X.pD_idem _ _ _ r (Or.inr hr)

protected def truncTopEquiv (hs : LTheory.SupportedIn X.pD 0 (N + 1 + 1)) : LTheory.KarHtpyEquiv X.pD (X.truncTopIdem hs) :=
  X.ΨEquiv.symm.trans (X.ΨEquiv.trunc X.pD_idem _ _ _)

private def truncTop (hs : LTheory.SupportedIn X.pD 0 (N + 1 + 1)) : LTheory.PairOn P :=
  (X.transportD (X.truncTopEquiv hs) (X.truncTopIdem_idem hs)).toPairOn
    (X.supportedIn_truncTopIdem hs)

@[simp]
lemma truncTop_pD (hs : LTheory.SupportedIn X.pD 0 (N + 1 + 1)) :
    (X.truncTop hs).pD = X.truncTopIdem hs := rfl

end RelRawPair

namespace TriadOn

variable {P : LTheory.SymPoincare J N} {W : LTheory.PairData P} (T : LTheory.TriadOn W (LTheory.PairData.zero P))

protected abbrev pZc : LTheory.cone T.Φ ⟶ LTheory.cone T.Φ := LTheory.coneMap (Compression.dualHom J (N + 1 + 1) T.pE) T.coneIdem₀ T.Φ_comm

lemma pZc_idem : T.pZc ≫ T.pZc = T.pZc :=
  coneMap_idem _ (dualHom_idem T.pE_idem) (coneMap_idem _ W.pD_idem T.pE_idem)

lemma pZc_f_neg {k : ℤ} (hk : k < 0) : T.pZc.f k = 0 := by
  have h₁ : T.pE.f (N + 1 + 1 - (k - 1)) = 0 := T.support _ (by omega)
  have h₂ : W.pD.f (k - 1) = 0 := W.support _ (by omega)
  have h₃ : T.pE.f k = 0 := T.support _ (by omega)
  rw [coneMap_f _ k (k - 1) (by simp)]
  simp [coneMap_f _ k (k - 1) (by simp), h₁, h₂, h₃]

lemma pZc_f_zero : T.pZc.f 0 =
    sndX T.Φ 0 ≫ sndX T.i₀ 0 ≫ T.pE.f 0 ≫ inrX T.i₀ 0 ≫ inrX T.Φ 0 := by
  have h₁ : T.pE.f (N + 1 + 1 - -1) = 0 := T.support _ (by omega)
  have h₂ : W.pD.f (-1) = 0 := W.support _ (by omega)
  rw [coneMap_f _ 0 (-1) (by simp)]
  simp [coneMap_f _ 0 (-1) (by simp), h₁, h₂]

variable (a : T.E.X 0 ⟶ T.E.X (N + 1 + 1 - 0)) (b : T.E.X 0 ⟶ W.D.X 0) (c : T.E.X 0 ⟶ T.E.X 1)

protected def botS : (LTheory.cone T.Φ).X 0 ⟶ (LTheory.cone T.Φ).X 1 :=
  T.pZc.f 0 ≫ sndX T.Φ 0 ≫ sndX T.i₀ 0 ≫ (a ≫ inlX T.Φ 0 1 (by simp) +
    b ≫ inlX T.i₀ 0 1 (by simp) ≫ inrX T.Φ 1 + c ≫ inrX T.i₀ 1 ≫ inrX T.Φ 1) ≫ T.pZc.f 1

lemma botS_kar : T.pZc.f 0 ≫ T.botS a b c ≫ T.pZc.f 1 = T.botS a b c := by
  simp only [TriadOn.botS, ← assoc, idem_f T.pZc_idem]
  simp only [assoc, idem_f T.pZc_idem]

lemma botS_d (hab : T.pE.f 0 ≫ (a ≫ T.top 0 + b ≫ T.i₀.f 0 + c ≫ T.E.d 1 0) ≫ T.pE.f 0 =
    T.pE.f 0) : T.botS a b c ≫ (LTheory.cone T.Φ).d 1 0 = T.pZc.f 0 := by
  have h1 : T.pZc.f 1 ≫ (LTheory.cone T.Φ).d 1 0 = (LTheory.cone T.Φ).d 1 0 ≫ T.pZc.f 0 := T.pZc.comm 1 0
  have key : (a ≫ inlX T.Φ 0 1 (by simp) + b ≫ inlX T.i₀ 0 1 (by simp) ≫ inrX T.Φ 1 +
      c ≫ inrX T.i₀ 1 ≫ inrX T.Φ 1) ≫ (LTheory.cone T.Φ).d 1 0 ≫ sndX T.Φ 0 ≫ sndX T.i₀ 0 =
      a ≫ T.top 0 + b ≫ T.i₀.f 0 + c ≫ T.E.d 1 0 := by
    simp [d_sndX_assoc T.Φ 1 0 (by simp), d_sndX T.i₀ 1 0 (by simp), add_assoc]
  have hp0 : T.pZc.f 0 ≫ sndX T.Φ 0 ≫ sndX T.i₀ 0 = sndX T.Φ 0 ≫ sndX T.i₀ 0 ≫ T.pE.f 0 := by
    rw [pZc_f_zero]; simp
  calc T.botS a b c ≫ (LTheory.cone T.Φ).d 1 0 = (T.pZc.f 0 ≫ sndX T.Φ 0 ≫ sndX T.i₀ 0) ≫
        ((a ≫ inlX T.Φ 0 1 (by simp) + b ≫ inlX T.i₀ 0 1 (by simp) ≫ inrX T.Φ 1 +
          c ≫ inrX T.i₀ 1 ≫ inrX T.Φ 1) ≫ (LTheory.cone T.Φ).d 1 0 ≫ sndX T.Φ 0 ≫ sndX T.i₀ 0) ≫
          T.pE.f 0 ≫ inrX T.i₀ 0 ≫ inrX T.Φ 0 := by
        simp only [TriadOn.botS, assoc]
        rw [h1, pZc_f_zero]
    _ = T.pZc.f 0 := by
        rw [key, hp0, assoc, assoc, reassoc_of% hab, pZc_f_zero]

section General

variable [HasFiniteBiproducts V]

protected abbrev relBdRaw (hW : W.IsPoincare) : LTheory.RelRawPair P where
  D := T.ZD
  pD := T.pZ
  pD_idem := T.pZ_idem
  j := T.jZ
  j_kar := T.jZ_kar
  δφ := T.δφZ
  δφ_kar := T.δφZ_kar
  symm := T.δφZ_symm
  poincare := T.isKarEquiv_δφZ hW

@[simp] lemma relBdRaw_D_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hW : HSFormal.LTheory.PairData.IsPoincare.{_lu1, _lu0} W) (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RelRawPair.D.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.relBdRaw.{_lu0, _lu1} T hW)) n) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T)) (HAdd.hAdd.{0, 0, 0} n 1)) := by intros; rfl
@[simp] lemma relBdRaw_D_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hW : HSFormal.LTheory.PairData.IsPoincare.{_lu1, _lu0} W) (n n' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.RelRawPair.D.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.relBdRaw.{_lu0, _lu1} T hW)) n n') (Neg.neg.{_lu1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.TriadOn.Φ.{_lu0, _lu1} T)) (HAdd.hAdd.{0, 0, 0} n 1) (HAdd.hAdd.{0, 0, 0} n' 1))) := by intros; rfl
@[simp] lemma relBdRaw_j.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hW : HSFormal.LTheory.PairData.IsPoincare.{_lu1, _lu0} W), Eq.{_lu1 + 1} (HSFormal.LTheory.RelRawPair.j.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.relBdRaw.{_lu0, _lu1} T hW)) (HSFormal.LTheory.TriadOn.jZ.{_lu0, _lu1} T) := by intros; rfl
@[simp] lemma relBdRaw_pD.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hW : HSFormal.LTheory.PairData.IsPoincare.{_lu1, _lu0} W), Eq.{_lu1 + 1} (HSFormal.LTheory.RelRawPair.pD.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.relBdRaw.{_lu0, _lu1} T hW)) (HSFormal.LTheory.TriadOn.pZ.{_lu0, _lu1} T) := by intros; rfl
@[simp] lemma relBdRaw_δφ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} {P : HSFormal.LTheory.SymPoincare.{_lu1, _lu0} J N} {W : HSFormal.LTheory.PairData.{_lu1, _lu0} P} (T : HSFormal.LTheory.TriadOn.{_lu1, _lu0} W (HSFormal.LTheory.PairData.zero.{_lu1, _lu0} P)) [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hW : HSFormal.LTheory.PairData.IsPoincare.{_lu1, _lu0} W), Eq.{_lu1 + 1} (HSFormal.LTheory.RelRawPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.TriadOn.relBdRaw.{_lu0, _lu1} T hW)) (HSFormal.LTheory.TriadOn.δφZ.{_lu0, _lu1} T) := by intros; rfl
theorem exists_relBd (hW : W.IsPoincare)
    (hab : T.pE.f 0 ≫ (a ≫ T.top 0 + b ≫ T.i₀.f 0 + c ≫ T.E.d 1 0) ≫ T.pE.f 0 = T.pE.f 0) :
    ∃ Z : LTheory.PairOn P, Nonempty (LTheory.KarHtpyEquiv T.pZ Z.pD) := by
  obtain ⟨q₁, hq₁, hneg, hle, ⟨e₁⟩⟩ := exists_truncBot T.pZc (T.botS a b c) T.pZc_idem
    (fun k hk ↦ T.pZc_f_neg hk) (T.botS_kar a b c) (T.botS_d a b c hab)
  have hs₁ : LTheory.SupportedIn q₁ 0 (N + 1 + 1) := by
    intro r hr
    rcases hr with hr | hr
    · exact hneg r hr
    · rw [← hle, comp_f, T.pZ_support T.support le_rfl (by omega) r (Or.inr (by omega)),
        comp_zero]
  let X₁ := (T.relBdRaw hW).transportD e₁ hq₁
  exact ⟨X₁.truncTop hs₁, ⟨e₁.trans (X₁.truncTopEquiv hs₁)⟩⟩

end General

end TriadOn

namespace TriadOn

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {P : LTheory.SymPoincare A.inv N} {W : LTheory.PairData P}
  (T : LTheory.TriadOn W (LTheory.PairData.zero P))

variable (F) in

private def IsPoincareTopMod : Prop :=
  LTheory.IsKarEquiv (Compression.dualHom F.quot.inv (N + 1 + 1) (F.projF.mapH T.coneIdem₀)) (F.projF.mapH T.pE)
    (F.projF.mapDual T.Ψ₀)

lemma isKarEquiv_mapH_Φ (hT : T.IsPoincareTopMod F) :
    LTheory.IsKarEquiv (F.projF.mapH (Compression.dualHom A.inv (N + 1 + 1) T.pE)) (F.projF.mapH T.coneIdem₀)
      (F.projF.mapH T.Φ) := by
  have hc : F.projF.mapH T.coneIdem₀ ≫ F.projF.mapH T.coneIdem₀ = F.projF.mapH T.coneIdem₀ := by
    rw [← Functor.map_comp, coneMap_idem _ W.pD_idem T.pE_idem]
  have he : F.projF.mapH T.pE ≫ F.projF.mapH T.pE = F.projF.mapH T.pE := by
    rw [← Functor.map_comp, T.pE_idem]
  have h₁ := LTheory.IsKarEquiv.transposeHom hc he hT
  rw [LTheory.InvFunctor.transposeHom_mapDual] at h₁
  have h₂ := h₁.conjIso (F.projF.mapDualIso (N + 1 + 1) T.E).symm
  have e₁ : (F.projF.mapDualIso (N + 1 + 1) T.E).symm.inv ≫ Compression.dualHom F.quot.inv (N + 1 + 1)
      (F.projF.mapH T.pE) ≫ (F.projF.mapDualIso (N + 1 + 1) T.E).symm.hom =
      F.projF.mapH (Compression.dualHom A.inv (N + 1 + 1) T.pE) := by
    rw [F.projF.dualHom_mapH]; simp
  have e₂ : (F.projF.mapDualIso (N + 1 + 1) T.E).symm.inv ≫
      F.projF.mapDual (LTheory.transposeHom A.inv (N + 1 + 1) T.Ψ₀) = F.projF.mapH T.Φ := by
    rw [F.projF.mapDual_eq]; simp [TriadOn.Φ]
  rwa [e₁, e₂] at h₂

theorem contractibleMod_pZ (hT : T.IsPoincareTopMod F) : F.ContractibleMod T.pZ :=
  LTheory.KaroubiFiltration.contractibleMod_desusp_cone (dualHom_idem T.pE_idem)
    (coneMap_idem _ W.pD_idem T.pE_idem) T.Φ_kar (T.isKarEquiv_mapH_Φ hT)

end TriadOn

namespace TriadOn

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {P : LTheory.SymPoincare A.inv N} {W : LTheory.PairData P}
  (T : LTheory.TriadOn W (LTheory.PairData.zero P))

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.PairOn.nullCobordant_lift_of_contractibleMod (Z : LTheory.PairOn P)
    (hP : ∀ r, F.U (P.C.X r)) (hc : F.ContractibleMod Z.pD) :
    LTheory.NullCobordant (P.lift (U := F.U) hP) := by
  obtain ⟨M⟩ := LTheory.KaroubiFiltration.exists_subModel Z.pD_idem Z.support hc
  have hp' : F.inclI.mapH M.e ≫ F.inclI.mapH M.e = F.inclI.mapH M.e := by
    rw [← Functor.map_comp, M.e_idem]
  have hs' : LTheory.SupportedIn (F.inclI.mapH M.e) 0 (N + 1) := fun r hr ↦ by
    change F.inclI.F.map (M.e.f r) = 0
    rw [M.support r hr, Functor.map_zero]
  exact (Z.toPair.transportD M.equiv hp' hs').nullCobordant_lift hP fun r ↦ (M.X.X r).2

theorem nullCobordant_lift_of_relBd (hP : ∀ r, F.U (P.C.X r)) (hW : W.IsPoincare)
    (hT : T.IsPoincareTopMod F) (hE : LTheory.SupportedIn T.pE 1 (N + 1 + 1)) :
    LTheory.NullCobordant (P.lift (U := F.U) hP) :=
  (T.relBd hW hE).nullCobordant_lift_of_contractibleMod F hP (T.contractibleMod_pZ hT)

theorem nullCobordant_lift_of_relBd' (hP : ∀ r, F.U (P.C.X r)) (hW : W.IsPoincare)
    (hT : T.IsPoincareTopMod F) (a : T.E.X 0 ⟶ T.E.X (N + 1 + 1 - 0)) (b : T.E.X 0 ⟶ W.D.X 0)
    (c : T.E.X 0 ⟶ T.E.X 1)
    (hab : T.pE.f 0 ≫ (a ≫ T.top 0 + b ≫ T.i₀.f 0 + c ≫ T.E.d 1 0) ≫ T.pE.f 0 = T.pE.f 0) :
    LTheory.NullCobordant (P.lift (U := F.U) hP) := by
  obtain ⟨Z, ⟨e⟩⟩ := T.exists_relBd a b c hW hab
  exact Z.nullCobordant_lift_of_contractibleMod F hP ((T.contractibleMod_pZ hT).of_karHtpyEquiv e)

end TriadOn

namespace KaroubiFiltration

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ}

theorem RelLift.exists_cascade_kill (R : F.RelLift N) {K : ℤ → A} (k : ∀ r, K r ⟶ R.X r)
    (hk : ∀ r, LTheory.FactorsThrough F.U (k r)) : ∃ c : R.Cascade, ∀ r, k r ≫ (c.σ r).πU = 0 := by
  obtain ⟨c, hc⟩ := R.toSymLift.exists_cascade_with
    (fun r τ ↦ ((R.j (r + 1) ≫ R.d (r + 1) r - R.B.d (r + 1) r ≫ R.j r) ≫ τ.πU = 0 ∧
      (A.inv.star (R.j (N - r)) ≫ R.ψ r ≫ R.j r -
        (R.dualD r (r - 1) ≫ R.H (r - 1) r + R.H r (r + 1) ≫ R.d (r + 1) r)) ≫ τ.πU = 0) ∧
      k r ≫ τ.πU = 0)
    fun r ↦ ((eventually_comp_πU (R.j_comm _ _)).and (eventually_comp_πU (R.H_comm r))).and
      (eventually_comp_πU (hk r))
  refine ⟨⟨c, fun i k ↦ ?_, fun r ↦ (hc r).1.2⟩, fun r ↦ (hc r).2⟩
  by_cases h : i = k + 1
  · subst h; exact (hc k).1.1
  · rw [R.shape i k (by simp; omega), R.B.shape i k (by simp; omega)]; simp

theorem RelLift.exists_cascade_comp_jHom (R : F.RelLift N) {C : ChainComplex A ℤ} (g : C ⟶ R.B)
    (hC : ∀ r, F.U (C.X r)) : ∃ c : R.Cascade, g ≫ c.jHom = 0 := by
  obtain ⟨c, hc⟩ := R.exists_cascade_kill (fun r ↦ g.f r ≫ R.j r)
    fun r ↦ by simpa using LTheory.FactorsThrough.of_mem (hC r) (𝟙 _) (g.f r ≫ R.j r)
  exact ⟨c, by ext r; simpa using hc r⟩

end KaroubiFiltration

namespace TriadOn

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} {P : LTheory.SymPoincare A.inv N}
  {W : LTheory.PairData P} (T : LTheory.TriadOn W (LTheory.PairData.zero P))

variable (F) in

protected abbrev quotBd (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r)) : LTheory.SymPoincare F.quot.inv (N + 1) :=
  (W.toPairOn hW).toPair.toQuot F hP

lemma quotBd_φ_f (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r)) (r : ℤ) :
    (TriadOn.quotBd F hW hP).φ.f r = F.proj.F.map (LTheory.relTop W.δφ r) :=
  LTheory.SymPair.toClosed_φ_f _ _ _ r

lemma quot_triadCycle (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r)) :
    (F.proj.mapDualIso (N + 1) T.E).inv ≫
      F.proj.mapH (triadCycle W (LTheory.PairData.zero P) T.i₀ T.i₁ T.comm) =
    Compression.dualHom F.quot.inv (N + 1) (F.proj.mapH T.i₀) ≫ (TriadOn.quotBd F hW hP).φ ≫ F.proj.mapH T.i₀ := by
  ext r
  simp only [comp_f, LTheory.InvFunctor.mapDualIso_inv_f, LTheory.InvFunctor.mapH,
    Functor.mapHomologicalComplex_map_f, triadCycle_f, T.i₁_eq_zero, zero_f,
    A.inv.star_zero, zero_comp, sub_zero, dualHom_f, quotBd_φ_f, Functor.map_comp,
    F.proj.map_star]
  erw [id_comp, comp_f, quotBd_φ_f]; rfl

variable (F) in

private abbrev quotData (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r)) : LTheory.PairData (TriadOn.quotBd F hW hP) where
  D := F.proj.mapC T.E
  pD := F.proj.mapH T.pE
  pD_idem := by rw [← Functor.map_comp, T.pE_idem]
  support r hr := by
    change F.proj.F.map (T.pE.f r) = 0
    rw [T.support r hr, Functor.map_zero]
  j := F.proj.mapH T.i₀
  j_kar := by
    change F.proj.mapH W.pD ≫ _ ≫ _ = _
    simp only [← Functor.map_comp, T.i₀_kar]
  δφ := LTheory.homotopyCongr ((F.proj.F.mapHomotopy T.δφ).compLeft (F.proj.mapDualIso (N + 1) T.E).inv)
    (T.quot_triadCycle hW hP) (by simp)
  δφ_kar r r' := by
    change F.quot.inv.star (F.proj.F.map (T.pE.f (N + 1 - r))) ≫
        (𝟙 _ ≫ F.proj.F.map (T.δφ.hom r r')) ≫ F.proj.F.map (T.pE.f r') =
      𝟙 _ ≫ F.proj.F.map (T.δφ.hom r r')
    rw [id_comp, ← F.proj.map_star, ← Functor.map_comp, ← Functor.map_comp,
      ← dualHom_f, T.δφ_kar]
  symm := by
    have e : ((F.proj.F.mapHomotopy T.δφ).compLeft (F.proj.mapDualIso (N + 1) T.E).inv).hom =
        fun r r' ↦ F.proj.F.map (T.δφ.hom r r') := by
      funext r r'; simp <;> exact Category.id_comp _
    have hs := T.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hs ⊢
    change LTheory.transposeHomFamily F.quot.inv (N + 1)
      ((F.proj.F.mapHomotopy T.δφ).compLeft (F.proj.mapDualIso (N + 1) T.E).inv).hom =
        ((F.proj.F.mapHomotopy T.δφ).compLeft (F.proj.mapDualIso (N + 1) T.E).inv).hom
    rw [e, F.proj.transposeHomFamily_map, hs]

@[simp] lemma quotData_D : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (hW : W.IsPoincare) (hP : ∀ (r : ℤ), F.U (P.C.X r)), (HSFormal.LTheory.TriadOn.quotData F T hW hP).D = HSFormal.LTheory.InvFunctor.mapC F.proj T.E := by intros; rfl
@[simp] lemma quotData_j : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (hW : W.IsPoincare) (hP : ∀ (r : ℤ), F.U (P.C.X r)), (HSFormal.LTheory.TriadOn.quotData F T hW hP).j = HSFormal.LTheory.InvFunctor.mapH F.proj T.i₀ := by intros; rfl
@[simp] lemma quotData_pD : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (hW : W.IsPoincare) (hP : ∀ (r : ℤ), F.U (P.C.X r)), (HSFormal.LTheory.TriadOn.quotData F T hW hP).pD = HSFormal.LTheory.InvFunctor.mapH F.proj T.pE := by intros; rfl
@[simp] lemma quotData_δφ : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (hW : W.IsPoincare) (hP : ∀ (r : ℤ), F.U (P.C.X r)), (HSFormal.LTheory.TriadOn.quotData F T hW hP).δφ = HSFormal.LTheory.homotopyCongr ((F.proj.F.mapHomotopy T.δφ).compLeft (HSFormal.LTheory.InvFunctor.mapDualIso (N + 1) F.proj T.E).inv) (HSFormal.LTheory.TriadOn.quot_triadCycle T hW hP) (HSFormal.LTheory.TriadOn.quotData._proof_7 F T) := by intros; rfl
lemma quotData_δφ_hom (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r)) (r r' : ℤ) :
    (T.quotData F hW hP).δφ.hom r r' = F.proj.F.map (T.δφ.hom r r') := by
  simp [quotData] <;> exact Category.id_comp _

lemma relTop_quotData (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r)) (r : ℤ) :
    LTheory.relTop (T.quotData F hW hP).δφ r = F.proj.F.map (T.top r) := by
  simp only [LTheory.relTop, TriadOn.top, hTop, XIsoOfEq, eqToIso.hom, Functor.map_comp,
    eqToHom_map]; erw [quotData_δφ_hom]; rfl

lemma dualHom_coneComparison_comp_relDuality (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r)) :
    Compression.dualHom F.quot.inv (N + 1 + 1) (F.proj.coneComparison T.i₀) ≫
      LTheory.relDuality (T.quotData F hW hP).δφ = F.proj.mapDual T.Ψ₀ := by
  ext r
  have h₁ := congrArg F.quot.inv.star (F.proj.inrX_coneComparison_f T.i₀ (N + 1 + 1 - r))
  have h₂ := congrArg F.quot.inv.star
    (F.proj.inlX_coneComparison_f T.i₀ _ _ (down_rel_sub (N + 1) r))
  simp only [F.quot.inv.star_comp] at h₁ h₂
  erw [comp_f, dualHom_f, relDuality_f, relTop_quotData, quotBd_φ_f, LTheory.InvFunctor.mapDual_f, Ψ₀_f,
    comp_add, Linear.comp_units_smul]
  erw [reassoc_of% h₁, reassoc_of% h₂]
  simp only [LTheory.InvFunctor.mapH, Functor.mapHomologicalComplex_map_f, Functor.map_add,
    Functor.map_comp, Functor.map_units_smul, F.proj.map_star]; rfl

theorem isPoincareTopMod_iff (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r)) :
    T.IsPoincareTopMod F ↔ (T.quotData F hW hP).IsPoincare := by
  set c := F.proj.coneComparison T.i₀
  haveI : IsIso c := inferInstance
  have e₀ := F.proj.coneComparison_comp_map_coneMap T.i₀
    (comm_of_kar W.pD_idem T.pE_idem T.i₀_kar)
  have hR := T.dualHom_coneComparison_comp_relDuality hW hP
  have hc : (T.quotData F hW hP).coneIdem = c ≫ F.proj.mapH T.coneIdem₀ ≫ inv c := by
    rw [← assoc, e₀, assoc, IsIso.hom_inv_id, comp_id]; rfl
  have e₁ : Compression.dualHom F.quot.inv (N + 1 + 1) (inv c) ≫
      Compression.dualHom F.quot.inv (N + 1 + 1) (F.proj.mapH T.coneIdem₀) ≫ Compression.dualHom F.quot.inv (N + 1 + 1) c =
      Compression.dualHom F.quot.inv (N + 1 + 1) (T.quotData F hW hP).coneIdem := by
    erw [hc, dualHom_comp, dualHom_comp, assoc]; rfl
  have e₂ : Compression.dualHom F.quot.inv (N + 1 + 1) (inv c) ≫ F.proj.mapDual T.Ψ₀ =
      LTheory.relDuality (T.quotData F hW hP).δφ := by
    erw [← hR, ← assoc, ← dualHom_comp, IsIso.hom_inv_id, dualHom_id, id_comp]; rfl
  have e₃ : Compression.dualHom F.quot.inv (N + 1 + 1) c ≫
      Compression.dualHom F.quot.inv (N + 1 + 1) (T.quotData F hW hP).coneIdem ≫
        Compression.dualHom F.quot.inv (N + 1 + 1) (asIso (F.proj.coneComparison T.i₀)).inv =
      Compression.dualHom F.quot.inv (N + 1 + 1) (F.proj.mapH T.coneIdem₀) := by
    erw [← dualHom_comp, ← dualHom_comp, hc]
    congr 1
    dsimp only [c]; rw [asIso_inv]; erw [assoc, assoc, IsIso.inv_hom_id_assoc, assoc, IsIso.inv_hom_id, comp_id]
  unfold IsPoincareTopMod LTheory.PairData.IsPoincare
  change LTheory.IsKarEquiv (Compression.dualHom F.quot.inv (N + 1 + 1) (F.proj.mapH T.coneIdem₀)) (F.proj.mapH T.pE)
    (F.proj.mapDual T.Ψ₀) ↔ _
  constructor
  · intro h
    have h₁ := h.conjIso (LTheory.dualIso F.quot.inv (N + 1 + 1) (asIso c))
    simp only [dualIso_inv, dualIso_hom, asIso_inv, asIso_hom] at h₁
    rw [e₁, e₂] at h₁
    exact h₁
  · intro h
    have h₁ := h.conjIso (LTheory.dualIso F.quot.inv (N + 1 + 1) (asIso c)).symm
    simp only [Iso.symm_inv, Iso.symm_hom, dualIso_inv, dualIso_hom, asIso_inv, asIso_hom] at h₁
    erw [e₃, hR] at h₁
    exact h₁

end TriadOn

namespace TriadOn

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} {P : LTheory.SymPoincare A.inv N}
  {W : LTheory.PairData P} (T : LTheory.TriadOn W (LTheory.PairData.zero P)) (ε : T.E.X 0 ⟶ T.E.X 0)

private def epsF (r : ℤ) : T.E.X r ⟶ T.E.X r :=
  if h : r = 0 then (T.E.XIsoOfEq h).hom ≫ ε ≫ (T.E.XIsoOfEq h.symm).hom else 0

@[simp] lemma epsF_zero : T.epsF ε 0 = ε := by simp [epsF]

lemma epsF_ne {r : ℤ} (h : r ≠ 0) : T.epsF ε r = 0 := by simp [epsF, h]

private def qF (r : ℤ) : T.E.X r ⟶ T.E.X r := T.pE.f r - T.epsF ε r

lemma qF_ne {r : ℤ} (h : r ≠ 0) : T.qF ε r = T.pE.f r := by simp [qF, T.epsF_ne ε h]

lemma qF_zero : T.qF ε 0 = T.pE.f 0 - ε := by simp [qF]

lemma pE_f_idem (r : ℤ) : T.pE.f r ≫ T.pE.f r = T.pE.f r := by rw [← comp_f, T.pE_idem]

lemma pE_f_idem_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (r : ℤ) {Z : A.carrier} (h : T.E.X r ⟶ Z), CategoryTheory.CategoryStruct.comp (T.pE.f r) (CategoryTheory.CategoryStruct.comp (T.pE.f r) h) = CategoryTheory.CategoryStruct.comp (T.pE.f r) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.pE_f_idem _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable {T ε} (hp0 : T.pE.f 0 = 𝟙 _) (hε : ε ≫ ε = ε)

lemma qF_neg_one : T.qF ε (-1) = 0 := by
  rw [T.qF_ne ε (by omega), T.support (-1) (by omega)]

include hp0 in
lemma p_qF (r : ℤ) : T.pE.f r ≫ T.qF ε r = T.qF ε r := by
  by_cases h : r = 0
  · subst h; rw [hp0, id_comp]
  · rw [T.qF_ne ε h, T.pE_f_idem]

include hp0 in
lemma qF_p (r : ℤ) : T.qF ε r ≫ T.pE.f r = T.qF ε r := by
  by_cases h : r = 0
  · subst h; rw [hp0, comp_id]
  · rw [T.qF_ne ε h, T.pE_f_idem]

include hp0 in
lemma d_zero_neg_one : T.E.d 0 (-1) = 0 := by
  rw [← id_comp (T.E.d 0 (-1)), ← hp0, T.pE.comm, T.support (-1) (by omega), comp_zero]

include hp0 hε in
lemma qF_idem (r : ℤ) : T.qF ε r ≫ T.qF ε r = T.qF ε r := by
  by_cases h : r = 0
  · subst h; simp [qF_zero, hp0, hε]
  · rw [T.qF_ne ε h, T.pE_f_idem]

lemma map_qF (hU : LTheory.FactorsThrough F.U ε) (r : ℤ) :
    F.proj.F.map (T.qF ε r) = F.proj.F.map (T.pE.f r) := by
  rw [F.proj_map_eq_iff, qF, sub_sub_cancel_left]
  by_cases h : r = 0
  · subst h; simpa using hU.neg
  · rw [T.epsF_ne ε h, neg_zero]; exact LTheory.FactorsThrough.zero

variable (T ε)

private abbrev flatE : ChainComplex A ℤ where
  X := T.E.X
  d i j := T.pE.f i ≫ T.E.d i j ≫ T.qF ε j
  shape i j h := by simp [T.E.shape i j h]
  d_comp_d' i j k _ hjk := by
    by_cases h : j = 0
    · subst h
      obtain rfl : k = -1 := by simp at hjk; omega
      simp [qF_neg_one]
    · simp only [assoc, T.qF_ne ε h, T.pE_f_idem_assoc, T.pE.comm_assoc j k,
        HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]

@[simp] lemma flatE_X : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (ε : T.E.X 0 ⟶ T.E.X 0) (a : ℤ), (T.flatE ε).X a = T.E.X a := by intros; rfl
@[simp] lemma flatE_d : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (ε : T.E.X 0 ⟶ T.E.X 0) (i j : ℤ), (T.flatE ε).d i j = CategoryTheory.CategoryStruct.comp (T.pE.f i) (CategoryTheory.CategoryStruct.comp (T.E.d i j) (T.qF ε j)) := by intros; rfl
private def flatTo : T.E ⟶ T.flatE ε where
  f r := T.qF ε r
  comm' i j hij := by
    by_cases h : i = 0
    · subst h
      obtain rfl : j = -1 := by simp at hij; omega
      simp [qF_neg_one]
    · simp only [flatE_d]
      rw [T.qF_ne ε h, ← assoc, T.pE_f_idem, T.pE.comm_assoc, p_qF hp0]

@[simp] lemma flatTo_f : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (ε : T.E.X 0 ⟶ T.E.X 0) (hp0 : T.pE.f 0 = CategoryTheory.CategoryStruct.id (T.E.X 0)) (r : ℤ), (T.flatTo ε hp0).f r = T.qF ε r := by intros; rfl
private def flatP : T.flatE ε ⟶ T.flatE ε where
  f r := T.qF ε r
  comm' i j hij := by
    by_cases h : i = 0
    · subst h
      obtain rfl : j = -1 := by simp at hij; omega
      simp [qF_neg_one]
    · simp only [flatE_d]
      rw [T.qF_ne ε h, ← assoc, T.pE_f_idem, assoc, assoc, qF_idem hp0 hε]

@[simp] lemma flatP_f : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (ε : T.E.X 0 ⟶ T.E.X 0) (hp0 : T.pE.f 0 = CategoryTheory.CategoryStruct.id (T.E.X 0)) (hε : CategoryTheory.CategoryStruct.comp ε ε = ε) (r : ℤ), (T.flatP ε hp0 hε).f r = T.qF ε r := by intros; rfl
lemma flatP_idem : T.flatP ε hp0 hε ≫ T.flatP ε hp0 hε = T.flatP ε hp0 hε := by
  ext r; exact qF_idem hp0 hε r

lemma flatTo_flatP : T.flatTo ε hp0 ≫ T.flatP ε hp0 hε = T.flatTo ε hp0 := by
  ext r; exact qF_idem hp0 hε r

lemma flatP_support (hN : 0 ≤ N + 1) : LTheory.SupportedIn (T.flatP ε hp0 hε) 0 (N + 1 + 1) :=
  fun r hr ↦ by rw [flatP_f, T.qF_ne ε (by omega), T.support r hr]

lemma flat_comm : W.j ≫ T.i₀ ≫ T.flatTo ε hp0 = (LTheory.PairData.zero P).j ≫ 0 := by
  rw [← assoc, T.j_comp_i₀, zero_comp, comp_zero]

lemma flat_triadCycle : Compression.dualHom A.inv (N + 1) (T.flatTo ε hp0) ≫
    triadCycle W (LTheory.PairData.zero P) T.i₀ T.i₁ T.comm ≫ T.flatTo ε hp0 =
    triadCycle W (LTheory.PairData.zero P) (T.i₀ ≫ T.flatTo ε hp0) 0 (T.flat_comm ε hp0) := by
  ext r
  simp [triadCycle_f, T.i₁_eq_zero, A.inv.star_comp]

private def flatδφ : Homotopy (triadCycle W (LTheory.PairData.zero P) (T.i₀ ≫ T.flatTo ε hp0) 0
    (T.flat_comm ε hp0)) 0 :=
  LTheory.homotopyCongr ((T.δφ.compRight (T.flatTo ε hp0)).compLeft
    (Compression.dualHom A.inv (N + 1) (T.flatTo ε hp0))) (T.flat_triadCycle ε hp0) (by simp)

lemma flatδφ_hom (r r' : ℤ) : (T.flatδφ ε hp0).hom r r' =
    (Compression.dualHom A.inv (N + 1) (T.flatTo ε hp0)).f r ≫ T.δφ.hom r r' ≫ (T.flatTo ε hp0).f r' := rfl

protected abbrev flat (hN : 0 ≤ N + 1) : LTheory.TriadOn W (LTheory.PairData.zero P) where
  E := T.flatE ε
  pE := T.flatP ε hp0 hε
  pE_idem := T.flatP_idem ε hp0 hε
  support := T.flatP_support ε hp0 hε hN
  i₀ := T.i₀ ≫ T.flatTo ε hp0
  i₀_kar := by rw [assoc, T.flatTo_flatP ε hp0 hε, ← assoc, T.pD_comp_i₀]
  i₁ := 0
  i₁_kar := by simp
  comm := T.flat_comm ε hp0
  δφ := T.flatδφ ε hp0
  δφ_kar r r' := by
    have h₁ : (Compression.dualHom A.inv (N + 1) (T.flatP ε hp0 hε)).f r ≫
        (Compression.dualHom A.inv (N + 1) (T.flatTo ε hp0)).f r = (Compression.dualHom A.inv (N + 1) (T.flatTo ε hp0)).f r := by
      rw [← comp_f, ← dualHom_comp, T.flatTo_flatP ε hp0 hε]
    have h₂ : (T.flatTo ε hp0).f r' ≫ (T.flatP ε hp0 hε).f r' = (T.flatTo ε hp0).f r' := by
      rw [← comp_f, T.flatTo_flatP ε hp0 hε]
    simp only [flatδφ_hom, assoc, h₂, reassoc_of% h₁]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    have e₁ : (T.flatδφ ε hp0).hom = fun r r' ↦ (Compression.dualHom A.inv (N + 1) (T.flatTo ε hp0)).f r ≫
          T.δφ.hom r r' ≫ (T.flatTo ε hp0).f r' := rfl
    rw [e₁, transposeHomFamily_conj', transposeHomFamily_eq T.symm]

lemma flat_δφ_hom (hN : 0 ≤ N + 1) (r r' : ℤ) : (T.flat ε hp0 hε hN).δφ.hom r r' =
    A.inv.star (T.qF ε (N + 1 - r)) ≫ T.δφ.hom r r' ≫ T.qF ε r' := rfl

omit hp0 in
lemma XIsoOfEq_star_qF {a a' : ℤ} (h : a = a') :
    (T.E.XIsoOfEq h).hom ≫ A.inv.star (T.qF ε a') = A.inv.star (T.qF ε a) ≫ (T.E.XIsoOfEq h).hom := by
  subst h; simp

lemma XIsoOfEq_star_qF_assoc : ∀ {A : HSFormal.LTheory.InvCat} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (ε : T.E.X 0 ⟶ T.E.X 0) {a a' : ℤ} (h : a = a') {Z : A.carrier} (h_1 : T.E.X a' ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq T.E h).hom (CategoryTheory.CategoryStruct.comp (A.inv.star (T.qF ε a')) h_1) = CategoryTheory.CategoryStruct.comp (A.inv.star (T.qF ε a)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq T.E h).hom h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.TriadOn.XIsoOfEq_star_qF _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma flat_top (hN : 0 ≤ N + 1) (r : ℤ) : (T.flat ε hp0 hε hN).top r =
    A.inv.star (T.qF ε (N + 1 + 1 - r)) ≫ T.top r ≫ T.qF ε r := by
  rw [TriadOn.top, hTop, flat_δφ_hom, TriadOn.top, hTop]
  change (T.E.XIsoOfEq (by omega : N + 1 + 1 - r = N + 1 - (r - 1))).hom ≫ _ = _
  rw [T.XIsoOfEq_star_qF_assoc ε]
  simp only [assoc]

private def flatFrom (hU : LTheory.FactorsThrough F.U ε) : F.proj.mapC (T.flatE ε) ⟶ F.proj.mapC T.E where
  f r := F.proj.F.map (T.qF ε r)
  comm' i j _ := by
    have h : T.pE.f i ≫ T.E.d i j ≫ T.pE.f j ≫ T.pE.f j = T.pE.f i ≫ T.E.d i j := by
      rw [T.pE_f_idem, ← T.pE.comm, T.pE_f_idem_assoc]
    simp only [Functor.mapHomologicalComplex_obj_d, flatE_d]
    change F.proj.F.map (T.qF ε i) ≫ F.proj.F.map (T.E.d i j) =
      F.proj.F.map (T.pE.f i ≫ T.E.d i j ≫ T.qF ε j) ≫ F.proj.F.map (T.qF ε j)
    simp only [Functor.map_comp, map_qF hU]
    simp only [← Functor.map_comp, assoc]
    rw [h]

@[simp] lemma flatFrom_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {P : HSFormal.LTheory.SymPoincare A.inv N} {W : HSFormal.LTheory.PairData P} (T : HSFormal.LTheory.TriadOn W (HSFormal.LTheory.PairData.zero P)) (ε : T.E.X 0 ⟶ T.E.X 0) (hU : HSFormal.LTheory.FactorsThrough F.U ε) (r : ℤ), (T.flatFrom ε hU).f r = F.proj.F.map (T.qF ε r) := by intros; rfl
theorem isPoincareTopMod_flat (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r))
    (hU : LTheory.FactorsThrough F.U ε) (hN : 0 ≤ N + 1) (hT : T.IsPoincareTopMod F) :
    (T.flat ε hp0 hε hN).IsPoincareTopMod F := by
  rw [isPoincareTopMod_iff _ hW hP] at hT ⊢
  have hfg : T.flatFrom ε hU ≫ F.proj.mapH (T.flatTo ε hp0) = F.proj.mapH (T.flatP ε hp0 hε) := by
    ext r
    change F.proj.F.map (T.qF ε r) ≫ F.proj.F.map (T.qF ε r) = F.proj.F.map (T.qF ε r)
    rw [← Functor.map_comp, qF_idem hp0 hε]
  have hgf : F.proj.mapH (T.flatTo ε hp0) ≫ T.flatFrom ε hU = F.proj.mapH T.pE := by
    ext r
    change F.proj.F.map (T.qF ε r) ≫ F.proj.F.map (T.qF ε r) = F.proj.F.map (T.pE.f r)
    rw [← Functor.map_comp, qF_idem hp0 hε, map_qF hU]
  have hfk : F.proj.mapH (T.flatP ε hp0 hε) ≫ T.flatFrom ε hU ≫ F.proj.mapH T.pE =
      T.flatFrom ε hU := by
    ext r
    change F.proj.F.map (T.qF ε r) ≫ F.proj.F.map (T.qF ε r) ≫ F.proj.F.map (T.pE.f r) =
      F.proj.F.map (T.qF ε r)
    rw [← Functor.map_comp, ← Functor.map_comp, qF_p hp0, qF_idem hp0 hε]
  have hj : F.proj.mapH (T.i₀ ≫ T.flatTo ε hp0) ≫ T.flatFrom ε hU = F.proj.mapH T.i₀ := by
    ext r
    change F.proj.F.map (T.i₀.f r ≫ T.qF ε r) ≫ F.proj.F.map (T.qF ε r) = F.proj.F.map (T.i₀.f r)
    rw [Functor.map_comp, map_qF hU, assoc, ← Functor.map_comp, T.pE_f_idem,
      ← Functor.map_comp, T.i₀_f_comp_pE_f]
  have hH (r r' : ℤ) : (Compression.dualHom F.quot.inv (N + 1) (F.proj.mapH (T.flatTo ε hp0))).f r ≫
      (T.quotData F hW hP).δφ.hom r r' ≫ (F.proj.mapH (T.flatTo ε hp0)).f r' =
      ((T.flat ε hp0 hε hN).quotData F hW hP).δφ.hom r r' := by
    change F.quot.inv.star (F.proj.F.map (T.qF ε (N + 1 - r))) ≫
        (𝟙 _ ≫ F.proj.F.map (T.δφ.hom r r')) ≫ F.proj.F.map (T.qF ε r') =
      𝟙 _ ≫ F.proj.F.map (A.inv.star (T.qF ε (N + 1 - r)) ≫ T.δφ.hom r r' ≫ T.qF ε r')
    rw [id_comp, id_comp, Functor.map_comp, Functor.map_comp, F.proj.map_star]
  exact LiftComplex.isKarEquiv_relDuality_of_strict (TriadOn.quotBd F hW hP).p_idem
    (T.quotData F hW hP).pD_idem ((T.flat ε hp0 hε hN).quotData F hW hP).pD_idem
    (T.quotData F hW hP).j_kar ((T.flat ε hp0 hε hN).quotData F hW hP).j_kar _ _
    (TriadOn.quotBd F hW hP).dualHom_p_comp_φ (T.flatFrom ε hU) (F.proj.mapH (T.flatTo ε hp0)) hfg hgf
    hfk hj hH hT

theorem exists_flat (hT : T.IsPoincareTopMod F) (hp0 : T.pE.f 0 = 𝟙 _) (hN : 0 ≤ N + 1) :
    ∃ (ε : T.E.X 0 ⟶ T.E.X 0) (hε : ε ≫ ε = ε), LTheory.FactorsThrough F.U ε ∧
      ∃ (a : T.E.X 0 ⟶ T.E.X (N + 1 + 1 - 0)) (b : T.E.X 0 ⟶ W.D.X 0) (c : T.E.X 0 ⟶ T.E.X 1),
        (T.flat ε hp0 hε hN).pE.f 0 ≫ (a ≫ (T.flat ε hp0 hε hN).top 0 +
          b ≫ (T.flat ε hp0 hε hN).i₀.f 0 + c ≫ (T.flat ε hp0 hε hN).E.d 1 0) ≫
            (T.flat ε hp0 hε hN).pE.f 0 = (T.flat ε hp0 hε hN).pE.f 0 := by
  obtain ⟨ψ, -, ⟨H₁⟩, -⟩ := hT
  let ψ' : T.E.X 0 ⟶ (LTheory.cone T.i₀).X (N + 1 + 1 - 0) := F.liftQuotHom (ψ.f 0)
  let h' : T.E.X 0 ⟶ T.E.X 1 := F.liftQuotHom (H₁.hom 0 1)
  have hc := homotopy_comm H₁ 0 (-1) 1 (by simp) (by simp)
  dsimp only [LTheory.KaroubiFiltration.projF] at hc
  have key : F.proj.F.map (ψ' ≫ T.Ψ₀.f 0 - h' ≫ T.E.d 1 0) = F.proj.F.map (𝟙 _) := by
    let ψ0 : F.proj.F.obj (T.E.X 0) ⟶ F.proj.F.obj ((LTheory.cone T.i₀).X (N + 1 + 1 - 0)) := ψ.f 0
    let h1 : F.proj.F.obj (T.E.X 0) ⟶ F.proj.F.obj (T.E.X 1) := H₁.hom 0 1
    have hψ' : F.proj.F.map ψ' = ψ0 := F.map_liftQuotHom (ψ.f 0)
    have hh' : F.proj.F.map h' = h1 := F.map_liftQuotHom (H₁.hom 0 1)
    rw [Functor.map_sub, Functor.map_comp, Functor.map_comp, hψ', hh',
      CategoryTheory.Functor.map_id]
    have hc' : ψ0 ≫ F.proj.F.map (T.Ψ₀.f 0) =
        h1 ≫ F.proj.F.map (T.E.d 1 0) + 𝟙 (F.proj.F.obj (T.E.X 0)) := by
      simp only [comp_f, LTheory.InvFunctor.mapDual_f, Functor.mapHomologicalComplex_obj_d,
        Functor.mapHomologicalComplex_map_f, d_zero_neg_one hp0, Functor.map_zero,
        hp0, CategoryTheory.Functor.map_id] at hc
      erw [zero_comp, zero_add] at hc
      exact hc
    rw [sub_eq_iff_eq_add, hc', add_comm]
  have hu : LTheory.FactorsThrough F.U (ψ' ≫ T.Ψ₀.f 0 - h' ≫ T.E.d 1 0 - 𝟙 _) :=
    (F.proj_map_eq_iff _ _).mp key
  obtain ⟨σ, hσ, g, hg⟩ := (F.factorsThrough_iff_target _).mp hu
  have hε : σ.idem ≫ σ.idem = σ.idem := Casc.idem_idem σ
  have hεU : LTheory.FactorsThrough F.U σ.idem := LTheory.FactorsThrough.of_mem (F.filt.mem _ σ hσ) σ.πE σ.ιE
  have huε : (ψ' ≫ T.Ψ₀.f 0 - h' ≫ T.E.d 1 0 - 𝟙 _) ≫ σ.idem =
      ψ' ≫ T.Ψ₀.f 0 - h' ≫ T.E.d 1 0 - 𝟙 _ := by
    rw [hg, assoc, Casc.ιE_idem]
  refine ⟨σ.idem, hε, hεU, ψ' ≫ A.inv.star (inrX T.i₀ (N + 1 + 1 - 0)),
    ψ' ≫ (((0 : ℤ) + 1).negOnePow • (A.inv.star (inlX T.i₀ (N + 1 - 0) (N + 1 + 1 - 0)
      (down_rel_sub (N + 1) 0)) ≫ LTheory.relTop W.δφ 0)), -h', ?_⟩
  have h1 : A.inv.star (T.qF σ.idem (N + 1 + 1 - 0)) ≫ T.top 0 = T.top 0 := by
    rw [T.qF_ne _ (by omega), star_pE_comp_top]
  have h2 : T.pE.f 1 ≫ T.E.d 1 0 = T.E.d 1 0 := by rw [T.pE.comm, hp0, comp_id]
  have h3 : (ψ' ≫ T.Ψ₀.f 0 - h' ≫ T.E.d 1 0) ≫ T.qF σ.idem 0 = T.qF σ.idem 0 := by
    have e : ψ' ≫ T.Ψ₀.f 0 - h' ≫ T.E.d 1 0 =
        (ψ' ≫ T.Ψ₀.f 0 - h' ≫ T.E.d 1 0 - 𝟙 _) + 𝟙 _ := by abel
    rw [e, add_comp, id_comp, qF_zero, hp0, comp_sub, comp_id, huε, sub_self, zero_add]
  rw [flat_top]
  change T.qF σ.idem 0 ≫ ((ψ' ≫ A.inv.star (inrX T.i₀ (N + 1 + 1 - 0))) ≫
    (A.inv.star (T.qF σ.idem (N + 1 + 1 - 0)) ≫ T.top 0 ≫ T.qF σ.idem 0) +
    (ψ' ≫ (((0 : ℤ) + 1).negOnePow • (A.inv.star (inlX T.i₀ (N + 1 - 0) (N + 1 + 1 - 0)
      (down_rel_sub (N + 1) 0)) ≫ LTheory.relTop W.δφ 0))) ≫ (T.i₀.f 0 ≫ T.qF σ.idem 0) +
    (-h') ≫ (T.pE.f 1 ≫ T.E.d 1 0 ≫ T.qF σ.idem 0)) ≫ T.qF σ.idem 0 = T.qF σ.idem 0
  have e : (ψ' ≫ A.inv.star (inrX T.i₀ (N + 1 + 1 - 0))) ≫
      (A.inv.star (T.qF σ.idem (N + 1 + 1 - 0)) ≫ T.top 0 ≫ T.qF σ.idem 0) +
      (ψ' ≫ (((0 : ℤ) + 1).negOnePow • (A.inv.star (inlX T.i₀ (N + 1 - 0) (N + 1 + 1 - 0)
        (down_rel_sub (N + 1) 0)) ≫ LTheory.relTop W.δφ 0))) ≫ (T.i₀.f 0 ≫ T.qF σ.idem 0) +
      (-h') ≫ (T.pE.f 1 ≫ T.E.d 1 0 ≫ T.qF σ.idem 0) =
      (ψ' ≫ T.Ψ₀.f 0 - h' ≫ T.E.d 1 0) ≫ T.qF σ.idem 0 := by
    rw [Ψ₀_f, reassoc_of% h1, reassoc_of% h2]
    simp only [comp_add, add_comp, sub_comp, assoc, Linear.comp_units_smul,
      Linear.units_smul_comp, neg_comp]
    abel
  rw [e, h3, qF_idem hp0 hε, qF_idem hp0 hε]

end TriadOn

namespace KaroubiFiltration

open LiftComplex

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

variable (N : ℤ) in

private abbrev RelLift.ofQuotFam (B : ChainComplex A ℤ) (pB : B ⟶ B) (ψ : ∀ r, B.X (N - r) ⟶ B.X r)
    (φ : Compression.dualComplex F.quot.inv N (F.proj.mapC B) ⟶ F.proj.mapC B)
    (hφ : ∀ r, φ.f r = F.proj.F.map (ψ r))
    (D : ChainComplex F.quot ℤ) (top : ℤ) (hD : ∀ i k, top < i → D.d i k = 0)
    (j : F.proj.mapC B ⟶ D) (hj : F.proj.mapH pB ≫ j = j)
    (δφ : Homotopy (Compression.dualHom F.quot.inv N j ≫ φ ≫ j) 0)
    (hδφ : LTheory.IsSymmHomotopy F.quot.inv N δφ) : F.RelLift N where
  X r := (D.X r).as
  d i k := F.liftQuotHom (D.d i k)
  shape i k h := F.liftQuotHom_zero (D.shape i k h)
  d_comp_d i k l := by
    simpa using (F.proj_map_eq_iff (F.liftQuotHom (D.d i k) ≫ F.liftQuotHom (D.d k l)) 0).mp
      (by erw [Functor.map_comp, map_liftQuotHom, map_liftQuotHom, D.d_comp_d, Functor.map_zero]; rfl)
  top := top
  d_eq_zero i k h := F.liftQuotHom_zero (hD i k h)
  B := B
  ψ := ψ
  j r := pB.f r ≫ F.liftQuotHom (j.f r)
  j_comm i k := (F.proj_map_eq_iff _ _).mp (by
    have h : (F.proj.F.map (pB.f i) ≫ j.f i) ≫ D.d i k =
        F.proj.F.map (B.d i k) ≫ F.proj.F.map (pB.f k) ≫ j.f k := by
      have h0 := (F.proj.mapH pB ≫ j).comm i k
      simp only [comp_f, LTheory.InvFunctor.mapH, Functor.mapHomologicalComplex_map_f,
        Functor.mapHomologicalComplex_obj_d, assoc] at h0
      exact h0
    have h1 : F.proj.F.map (F.liftQuotHom (j.f i)) = j.f i := F.map_liftQuotHom (j.f i)
    have h2 : F.proj.F.map (F.liftQuotHom (j.f k)) = j.f k := F.map_liftQuotHom (j.f k)
    have h3 : F.proj.F.map (F.liftQuotHom (D.d i k)) = D.d i k := F.map_liftQuotHom (D.d i k)
    change F.proj.F.map (pB.f i ≫ F.liftQuotHom (j.f i)) ≫ F.proj.F.map (F.liftQuotHom (D.d i k)) =
      F.proj.F.map (B.d i k) ≫ F.proj.F.map (pB.f k ≫ F.liftQuotHom (j.f k))
    erw [Functor.map_comp, Functor.map_comp, h1, h2, h3, h]; rfl)
  H := F.liftFamily D δφ.hom
  H_shape := liftFamily_shape δφ.hom δφ.zero
  H_comm r := (F.proj_map_eq_iff _ _).mp (by
    have hs : LTheory.transposeHomFamily F.quot.inv N δφ.hom = δφ.hom := by
      rw [← transposeHomotopy_hom]; exact hδφ
    have hj' (k : ℤ) : F.proj.F.map (pB.f k) ≫ j.f k = j.f k := congrArg (fun f ↦ f.f k) hj
    have hjl (k : ℤ) : F.proj.F.map (F.liftQuotHom (j.f k)) = j.f k := F.map_liftQuotHom (j.f k)
    have hjs (k : ℤ) : F.proj.F.map (A.inv.star (pB.f k ≫ F.liftQuotHom (j.f k))) =
        F.quot.inv.star (j.f k) := by
      erw [F.proj.map_star, Functor.map_comp, hjl, hj']; rfl
    have hjm (k : ℤ) : F.proj.F.map (pB.f k ≫ F.liftQuotHom (j.f k)) = j.f k := by
      erw [Functor.map_comp, hjl, hj']
    have hcomm := δφ.comm r
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)] at hcomm
    simp only [comp_f, dualHom_f, dualComplex_d, zero_f, add_zero] at hcomm
    rw [Functor.map_comp, Functor.map_comp, hjs, hjm, ← hφ]
    simp only [Functor.map_comp, Functor.map_add, Casc.map_units_smul, F.proj.map_star]
    erw [map_liftQuotHom, map_liftQuotHom, map_liftFamily δφ.hom hs, map_liftFamily δφ.hom hs]
    exact hcomm)

@[simp] lemma RelLift.ofQuotFam_B : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (pB : B ⟶ B) (ψ : (r : ℤ) → B.X (N - r) ⟶ B.X r) (φ : HSFormal.Compression.dualComplex F.quot.inv N (HSFormal.LTheory.InvFunctor.mapC F.proj B) ⟶ HSFormal.LTheory.InvFunctor.mapC F.proj B) (hφ : ∀ (r : ℤ), φ.f r = F.proj.F.map (ψ r)) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : HSFormal.LTheory.InvFunctor.mapC F.proj B ⟶ D) (hj : CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.mapH F.proj pB) j = j) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).B = B := by intros; rfl
@[simp] lemma RelLift.ofQuotFam_H : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (pB : B ⟶ B) (ψ : (r : ℤ) → B.X (N - r) ⟶ B.X r) (φ : HSFormal.Compression.dualComplex F.quot.inv N (HSFormal.LTheory.InvFunctor.mapC F.proj B) ⟶ HSFormal.LTheory.InvFunctor.mapC F.proj B) (hφ : ∀ (r : ℤ), φ.f r = F.proj.F.map (ψ r)) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : HSFormal.LTheory.InvFunctor.mapC F.proj B ⟶ D) (hj : CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.mapH F.proj pB) j = j) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (r r' : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).H r r' = F.liftFamily D δφ.hom r r' := by intros; rfl
@[simp] lemma RelLift.ofQuotFam_X : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (pB : B ⟶ B) (ψ : (r : ℤ) → B.X (N - r) ⟶ B.X r) (φ : HSFormal.Compression.dualComplex F.quot.inv N (HSFormal.LTheory.InvFunctor.mapC F.proj B) ⟶ HSFormal.LTheory.InvFunctor.mapC F.proj B) (hφ : ∀ (r : ℤ), φ.f r = F.proj.F.map (ψ r)) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : HSFormal.LTheory.InvFunctor.mapC F.proj B ⟶ D) (hj : CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.mapH F.proj pB) j = j) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (r : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).X r = (D.X r).as := by intros; rfl
@[simp] lemma RelLift.ofQuotFam_d : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (pB : B ⟶ B) (ψ : (r : ℤ) → B.X (N - r) ⟶ B.X r) (φ : HSFormal.Compression.dualComplex F.quot.inv N (HSFormal.LTheory.InvFunctor.mapC F.proj B) ⟶ HSFormal.LTheory.InvFunctor.mapC F.proj B) (hφ : ∀ (r : ℤ), φ.f r = F.proj.F.map (ψ r)) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : HSFormal.LTheory.InvFunctor.mapC F.proj B ⟶ D) (hj : CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.mapH F.proj pB) j = j) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (i k : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).d i k = F.liftQuotHom (D.d i k) := by intros; rfl
@[simp] lemma RelLift.ofQuotFam_j : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (pB : B ⟶ B) (ψ : (r : ℤ) → B.X (N - r) ⟶ B.X r) (φ : HSFormal.Compression.dualComplex F.quot.inv N (HSFormal.LTheory.InvFunctor.mapC F.proj B) ⟶ HSFormal.LTheory.InvFunctor.mapC F.proj B) (hφ : ∀ (r : ℤ), φ.f r = F.proj.F.map (ψ r)) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : HSFormal.LTheory.InvFunctor.mapC F.proj B ⟶ D) (hj : CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.mapH F.proj pB) j = j) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (r : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).j r = CategoryTheory.CategoryStruct.comp (pB.f r) (F.liftQuotHom (j.f r)) := by intros; rfl
@[simp] lemma RelLift.ofQuotFam_top : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (pB : B ⟶ B) (ψ : (r : ℤ) → B.X (N - r) ⟶ B.X r) (φ : HSFormal.Compression.dualComplex F.quot.inv N (HSFormal.LTheory.InvFunctor.mapC F.proj B) ⟶ HSFormal.LTheory.InvFunctor.mapC F.proj B) (hφ : ∀ (r : ℤ), φ.f r = F.proj.F.map (ψ r)) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : HSFormal.LTheory.InvFunctor.mapC F.proj B ⟶ D) (hj : CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.mapH F.proj pB) j = j) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).top = top := by intros; rfl
@[simp] lemma RelLift.ofQuotFam_ψ : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (pB : B ⟶ B) (ψ : (r : ℤ) → B.X (N - r) ⟶ B.X r) (φ : HSFormal.Compression.dualComplex F.quot.inv N (HSFormal.LTheory.InvFunctor.mapC F.proj B) ⟶ HSFormal.LTheory.InvFunctor.mapC F.proj B) (hφ : ∀ (r : ℤ), φ.f r = F.proj.F.map (ψ r)) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : HSFormal.LTheory.InvFunctor.mapC F.proj B ⟶ D) (hj : CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.InvFunctor.mapH F.proj pB) j = j) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp φ j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (r : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).ψ r = ψ r := by intros; rfl
variable {F}

private def RelLift.ofQuotFamIso {N : ℤ} (B : ChainComplex A ℤ) (pB : B ⟶ B)
    (ψ : ∀ r, B.X (N - r) ⟶ B.X r) (φ : Compression.dualComplex F.quot.inv N (F.proj.mapC B) ⟶ F.proj.mapC B)
    (hφ : ∀ r, φ.f r = F.proj.F.map (ψ r))
    (D : ChainComplex F.quot ℤ) (top : ℤ) (hD : ∀ i k, top < i → D.d i k = 0)
    (j : F.proj.mapC B ⟶ D) (hj : F.proj.mapH pB ≫ j = j)
    (δφ : Homotopy (Compression.dualHom F.quot.inv N j ≫ φ ≫ j) 0) (hδφ : LTheory.IsSymmHomotopy F.quot.inv N δφ) :
    (KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).toSymLift.quotComplex ≅ D :=
  Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun i k _ ↦ by
    simp only [Iso.refl_hom, KaroubiFiltration.SymLift.quotComplex_d, KaroubiFiltration.RelLift.toSymLift,
      KaroubiFiltration.RelLift.ofQuotFam_d]; erw [map_liftQuotHom, id_comp, comp_id])

theorem exists_relLiftFam {N : ℤ} (B : ChainComplex A ℤ) (pB : B ⟶ B) (hpB : pB ≫ pB = pB)
    (ψ : ∀ r, B.X (N - r) ⟶ B.X r) (φ : Compression.dualComplex F.quot.inv N (F.proj.mapC B) ⟶ F.proj.mapC B)
    (hφ : ∀ r, φ.f r = F.proj.F.map (ψ r))
    (D : ChainComplex F.quot ℤ) (top : ℤ) (hD : ∀ i k, top < i → D.d i k = 0)
    (j : F.proj.mapC B ⟶ D) (hj : F.proj.mapH pB ≫ j = j)
    (δφ : Homotopy (Compression.dualHom F.quot.inv N j ≫ φ ≫ j) 0) (hδφ : LTheory.IsSymmHomotopy F.quot.inv N δφ)
    {C : ChainComplex A ℤ} (g : C ⟶ B) (hC : ∀ r, F.U (C.X r)) :
    ∃ (D'' : ChainComplex A ℤ) (j'' : B ⟶ D'')
      (H : ∀ r r', (Compression.dualComplex A.inv N D'').X r ⟶ D''.X r') (e : F.proj.mapC D'' ≅ D),
      pB ≫ j'' = j'' ∧ g ≫ j'' = 0 ∧
      (∀ r r', ¬ (ComplexShape.down ℤ).Rel r' r → H r r' = 0) ∧
      (∀ r, A.inv.star (j''.f (N - r)) ≫ ψ r ≫ j''.f r =
        (Compression.dualComplex A.inv N D'').d r (r - 1) ≫ H (r - 1) r + H r (r + 1) ≫ D''.d (r + 1) r) ∧
      LTheory.transposeHomFamily A.inv N (C := D'') (D := D'') H = H ∧
      F.proj.mapH j'' ≫ e.hom = j ∧
      (∀ r r', (Compression.dualHom F.quot.inv N e.hom).f r ≫ F.proj.F.map (H r r') ≫ e.hom.f r' =
        δφ.hom r r') ∧
      (∀ i k, D.d i k = 0 → D''.d i k = 0) ∧ (∀ r, j.f r = 0 → j''.f r = 0) ∧
      (∀ r r', δφ.hom r r' = 0 → δφ.hom (N - r') (N - r) = 0 → H r r' = 0) := by
  have hs : LTheory.transposeHomFamily F.quot.inv N δφ.hom = δφ.hom := by
    rw [← transposeHomotopy_hom]; exact hδφ
  obtain ⟨c, hc⟩ := (KaroubiFiltration.RelLift.ofQuotFam F N B pB ψ φ hφ D top hD j hj δφ hδφ).exists_cascade_comp_jHom
    g hC
  refine ⟨c.complex, c.jHom, c.relH,
    c.toSymCascade.quotIso ≪≫ KaroubiFiltration.RelLift.ofQuotFamIso B pB ψ φ hφ D top hD j hj δφ hδφ, ?_, hc,
    fun r r' h ↦ ?_, c.relH_comm, c.relH_symm (liftFamily_symm δφ.hom δφ.zero).symm, ?_, ?_,
    fun i k h ↦ c.toSymCascade.complex_d_eq_zero (F.liftQuotHom_zero h),
    fun r h ↦ by simp [F.liftQuotHom_zero h], fun r r' h₁ h₂ ↦ ?_⟩
  · ext r
    simp only [comp_f, KaroubiFiltration.RelLift.Cascade.jHom_f, KaroubiFiltration.RelLift.ofQuotFam_j]
    rw [← assoc, ← assoc, f_idem pB hpB]
  · simp [KaroubiFiltration.RelLift.Cascade.relH, liftFamily_shape δφ.hom δφ.zero r r' h]
  · ext r
    have hq : F.proj.F.map (c.jHom.f r) ≫ c.quotIso.hom.f r =
        F.proj.F.map (pB.f r ≫ F.liftQuotHom (j.f r)) := c.quot_jHom r
    have hjl : F.proj.F.map (F.liftQuotHom (j.f r)) = j.f r := F.map_liftQuotHom (j.f r)
    simp only [Iso.trans_hom, comp_f, LTheory.InvFunctor.mapH, Functor.mapHomologicalComplex_map_f]
    change F.proj.F.map (c.jHom.f r) ≫ c.quotIso.hom.f r ≫ 𝟙 _ = j.f r
    erw [comp_id]
    rw [hq, Functor.map_comp, hjl]
    exact congrArg (fun f ↦ f.f r) hj
  · intro r r'
    have := c.quot_relH r r'
    simp only [Iso.trans_hom, dualHom_comp, comp_f, assoc, KaroubiFiltration.RelLift.ofQuotFamIso,
      Hom.isoOfComponents_hom_f, Iso.refl_hom, dualHom_f] at this ⊢
    erw [F.quot.inv.star_id, id_comp, comp_id, this]
    exact map_liftFamily δφ.hom hs r r'
  · simp [KaroubiFiltration.RelLift.Cascade.relH, liftFamily_eq_zero δφ.hom h₁ h₂]

end KaroubiFiltration

namespace TriadOn

open LiftComplex

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} {P : LTheory.SymPoincare A.inv N}
  {W : LTheory.PairData P}

theorem exists_of_quotPair (hW : W.IsPoincare) (hP : ∀ r, F.U (P.C.X r))
    (Y : LTheory.PairOn (TriadOn.quotBd F hW hP)) (lo : ℤ) (hlo : 0 ≤ lo) (hsY : LTheory.SupportedIn Y.pD lo (N + 1 + 1))
    (hpY : ∀ r, lo ≤ r → r ≤ N + 1 + 1 → Y.pD.f r = 𝟙 _) :
    ∃ T : LTheory.TriadOn W (LTheory.PairData.zero P), T.IsPoincareTopMod F ∧ LTheory.SupportedIn T.pE lo (N + 1 + 1) ∧
      ∀ r, lo ≤ r → r ≤ N + 1 + 1 → T.pE.f r = 𝟙 _ := by
  obtain ⟨D, pD, pD_idem, support, j, j_kar, δφ, δφ_kar, symm, poincare⟩ := Y
  dsimp only at hpY hsY ⊢
  have hp0 : ∀ r, ¬ (lo ≤ r ∧ r ≤ N + 1 + 1) → pD.f r = 0 := fun r h ↦ hsY r (by omega)
  have hjp : j ≫ pD = j := kar_right pD_idem j_kar
  have hpj : (TriadOn.quotBd F hW hP).p ≫ j = j := kar_left (TriadOn.quotBd F hW hP).p_idem j_kar
  let δφ' : Homotopy (Compression.dualHom F.quot.inv (N + 1) (j ≫ LiftComplex.karTruncTo pD pD_idem) ≫
      (TriadOn.quotBd F hW hP).φ ≫ (j ≫ LiftComplex.karTruncTo pD pD_idem)) 0 :=
    LTheory.homotopyCongr ((δφ.compRight (LiftComplex.karTruncTo pD pD_idem)).compLeft
      (Compression.dualHom F.quot.inv (N + 1) (LiftComplex.karTruncTo pD pD_idem)))
      (by rw [dualHom_comp]; simp only [assoc]) (by simp)
  have hδ : ∀ r r', δφ'.hom r r' = δφ.hom r r' := fun r r' ↦ δφ_kar r r'
  have hδ' : ∀ a b, (¬ (lo ≤ N + 1 - a ∧ N + 1 - a ≤ N + 1 + 1) ∨ ¬ (lo ≤ b ∧ b ≤ N + 1 + 1)) →
      δφ'.hom a b = 0 := fun a b h ↦ by
    change (Compression.dualHom F.quot.inv (N + 1) pD).f a ≫ δφ.hom a b ≫ pD.f b = 0
    rcases h with h | h
    · rw [dualHom_f, hp0 _ h, Compression.StrictInvolution.star_zero, zero_comp]
    · rw [hp0 _ h, comp_zero, comp_zero]
  have hsymm' : LTheory.IsSymmHomotopy F.quot.inv (N + 1) δφ' := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at symm ⊢
    rw [show δφ'.hom = δφ.hom from funext₂ hδ]
    exact symm
  have hj' : F.proj.mapH W.pD ≫ j ≫ LiftComplex.karTruncTo pD pD_idem = j ≫ LiftComplex.karTruncTo pD pD_idem := by
    erw [← assoc]; exact congrArg (· ≫ _) hpj
  obtain ⟨D'', j'', H, e, hpj'', hgj, hHs, hHc, hHsymm, hje, hHe, hdd, hj0, hH0⟩ :=
    F.exists_relLiftFam W.D W.pD W.pD_idem (fun r ↦ LTheory.relTop W.δφ r) (TriadOn.quotBd F hW hP).φ
      (quotBd_φ_f hW hP) (LiftComplex.karTrunc pD pD_idem) (N + 1 + 1)
      (fun i k h ↦ by rw [karTrunc_d, hp0 i (by omega), zero_comp])
      (j ≫ LiftComplex.karTruncTo pD pD_idem) hj' δφ' hsymm' W.j hP
  have hd'' : ∀ i k, ¬ (lo ≤ i ∧ i ≤ N + 1 + 1 ∧ lo ≤ k ∧ k ≤ N + 1 + 1) → D''.d i k = 0 :=
    fun i k h ↦ hdd i k (by
      rw [karTrunc_d]
      by_cases hi : lo ≤ i ∧ i ≤ N + 1 + 1
      · rw [pD.comm, hp0 k (by omega), comp_zero]
      · rw [hp0 i hi, zero_comp])
  set τ := LiftComplex.degTrunc D'' lo (N + 1 + 1) hd''
  have hjr : ∀ r, ¬ (lo ≤ r ∧ r ≤ N + 1) → j''.f r = 0 := fun r h ↦ by
    by_cases h₀ : 0 ≤ r ∧ r ≤ N + 1
    · refine hj0 r ?_
      erw [comp_f, ← hjp, comp_f, hp0 r (by omega), comp_zero]
    · rw [← hpj'', comp_f, W.support r (by omega), zero_comp]
  have hi_kar : W.pD ≫ j'' ≫ τ = j'' := by
    ext r
    simp only [comp_f]
    by_cases h : lo ≤ r ∧ r ≤ N + 1
    · rw [degTrunc_f_of_mem hd'' ⟨h.1, by omega⟩, comp_id, ← comp_f, hpj'']
    · rw [hjr r h, zero_comp, comp_zero]
  have hHr : ∀ r r', (¬ (lo ≤ N + 1 - r ∧ N + 1 - r ≤ N + 1 + 1) ∨ ¬ (lo ≤ r' ∧ r' ≤ N + 1 + 1)) →
      H r r' = 0 := fun r r' h ↦ hH0 r r' (hδ' r r' h) (hδ' _ _ (by omega))
  have H_kar : ∀ r r', (Compression.dualHom A.inv (N + 1) τ).f r ≫ H r r' ≫ τ.f r' = H r r' := fun r r' ↦ by
    by_cases h : (lo ≤ N + 1 - r ∧ N + 1 - r ≤ N + 1 + 1) ∧ (lo ≤ r' ∧ r' ≤ N + 1 + 1)
    · rw [dualHom_f, degTrunc_f_of_mem hd'' h.1, degTrunc_f_of_mem hd'' h.2]
      erw [A.inv.star_id]
      rw [id_comp, comp_id]
    · rw [hHr r r' (by tauto)]; simp
  let T : LTheory.TriadOn W (LTheory.PairData.zero P) := ofRel (X₀ := W) j'' τ (degTrunc_idem hd'')
    (fun r hr ↦ supportedIn_degTrunc hd'' r (by omega)) hi_kar hgj H hHs hHc H_kar hHsymm
  refine ⟨T, ?_, supportedIn_degTrunc hd'', fun r h₁ h₂ ↦ degTrunc_f_of_mem hd'' ⟨h₁, h₂⟩⟩
  rw [isPoincareTopMod_iff T hW hP]
  have hτ : ∀ r, F.proj.F.map (τ.f r) = if lo ≤ r ∧ r ≤ N + 1 + 1 then 𝟙 _ else 0 := fun r ↦ by
    by_cases h : lo ≤ r ∧ r ≤ N + 1 + 1
    · rw [degTrunc_f_of_mem hd'' h, if_pos h, CategoryTheory.Functor.map_id]
    · rw [degTrunc_f_of_not_mem hd'' h, if_neg h, Functor.map_zero]
  have hfg : (e.hom ≫ LiftComplex.karTruncFrom pD pD_idem) ≫ LiftComplex.karTruncTo pD pD_idem ≫ e.inv =
      F.proj.mapH τ := by
    ext r
    simp only [comp_f, karTruncFrom_f, karTruncTo_f, LTheory.InvFunctor.mapH,
      Functor.mapHomologicalComplex_map_f, hτ]
    split_ifs with h
    · rw [hpY r h.1 h.2]; erw [comp_id, id_comp]; exact LTheory.KaroubiFiltration.iso_hom_inv_f e r
    · rw [hp0 r h]; simp; rfl
  have hgf : (LiftComplex.karTruncTo pD pD_idem ≫ e.inv) ≫ e.hom ≫ LiftComplex.karTruncFrom pD pD_idem = pD := by
    ext r; simp
  have hfk : F.proj.mapH τ ≫ (e.hom ≫ LiftComplex.karTruncFrom pD pD_idem) ≫ pD =
      e.hom ≫ LiftComplex.karTruncFrom pD pD_idem := by
    ext r
    simp only [comp_f, karTruncFrom_f, LTheory.InvFunctor.mapH, Functor.mapHomologicalComplex_map_f, hτ,
      assoc, f_idem pD pD_idem]
    split_ifs with h
    · erw [id_comp]
    · rw [hp0 r h]; simp; exact zero_comp
  have hj : F.proj.mapH j'' ≫ e.hom ≫ LiftComplex.karTruncFrom pD pD_idem = j := by
    erw [← assoc, hje, assoc, karTruncTo_comp_from, hjp]
  exact isKarEquiv_relDuality_of_strict (TriadOn.quotBd F hW hP).p_idem pD_idem
    (T.quotData F hW hP).pD_idem j_kar (T.quotData F hW hP).j_kar δφ (T.quotData F hW hP).δφ
    (TriadOn.quotBd F hW hP).dualHom_p_comp_φ _ _ hfg hgf hfk hj (fun r r' ↦ by
      have h₁ : (Compression.dualHom F.quot.inv (N + 1) e.inv).f r ≫ (Compression.dualHom F.quot.inv (N + 1) e.hom).f r =
          𝟙 _ := by
        rw [← comp_f, ← dualHom_comp, e.hom_inv_id, dualHom_id, id_f]
      have hk : ∀ {Z} (x : D.X r' ⟶ Z), (Compression.dualHom F.quot.inv (N + 1) (LiftComplex.karTruncTo pD pD_idem)).f r ≫
          δφ.hom r r' ≫ (LiftComplex.karTruncTo pD pD_idem).f r' ≫ x = δφ.hom r r' ≫ x :=
        fun x ↦ (reassoc_of% (δφ_kar r r')) x
      have hT : T.δφ.hom r r' = H r r' := rfl
      erw [quotData_δφ_hom, hT, dualHom_comp, comp_f, comp_f]
      simp only [assoc]
      rw [hk, ← hδ, ← hHe r r']
      simp only [assoc]
      erw [assoc, reassoc_of% h₁]
      erw [LTheory.KaroubiFiltration.iso_hom_inv_f, comp_id]; rfl) poincare

theorem nullCobordant_lift_of_isPoincareTopMod (T : LTheory.TriadOn W (LTheory.PairData.zero P))
    (hP : ∀ r, F.U (P.C.X r)) (hW : W.IsPoincare) (hT : T.IsPoincareTopMod F)
    (hp0 : T.pE.f 0 = 𝟙 _) (hN : 0 ≤ N + 1) : LTheory.NullCobordant (P.lift (U := F.U) hP) := by
  obtain ⟨ε, hε, hU, a, b, c, hab⟩ := T.exists_flat hT hp0 hN
  exact (T.flat ε hp0 hε hN).nullCobordant_lift_of_relBd' F hP hW
    (T.isPoincareTopMod_flat ε hp0 hε hW hP hU hN hT) a b c hab

theorem nullCobordant_lift_of_quotPair (hP : ∀ r, F.U (P.C.X r)) (hW : W.IsPoincare)
    (Y : LTheory.PairOn (TriadOn.quotBd F hW hP)) (hpY : ∀ r, 0 ≤ r → r ≤ N + 1 + 1 → Y.pD.f r = 𝟙 _)
    (hN : 0 ≤ N + 1) : LTheory.NullCobordant (P.lift (U := F.U) hP) := by
  obtain ⟨T, hT, -, hp0⟩ := exists_of_quotPair hW hP Y 0 le_rfl Y.support hpY
  exact T.nullCobordant_lift_of_isPoincareTopMod hP hW hT (hp0 0 le_rfl (by omega)) hN

theorem exists_relCobordant_of_quotPair (hP : ∀ r, F.U (P.C.X r)) (hW : W.IsPoincare)
    (Y : LTheory.PairOn (TriadOn.quotBd F hW hP)) (hsY : LTheory.SupportedIn Y.pD 1 (N + 1 + 1))
    (hpY : ∀ r, 1 ≤ r → r ≤ N + 1 + 1 → Y.pD.f r = 𝟙 _) :
    ∃ Z : LTheory.PairOn P, (W.toPairOn hW).RelCobordant Z ∧ F.ContractibleMod Z.pD := by
  obtain ⟨T, hT, hs, -⟩ := exists_of_quotPair hW hP Y 1 zero_le_one hsY hpY
  exact ⟨T.relBd hW hs, T.relCobordant_relBd hs hW, T.contractibleMod_pZ hT⟩

end TriadOn

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.LiftingPairLine
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex

noncomputable section

namespace SymPoincare

variable {A B : LTheory.InvCat} {N : ℤ}

@[simp]
lemma map_hom_inv (e : A ≅ B) (P : LTheory.SymPoincare A.inv N) : (P.map e.hom).map e.inv = P := by
  change P.map (e.hom ≫ e.inv) = P
  rw [e.hom_inv_id]
  rfl

@[simp]
lemma map_inv_hom (e : A ≅ B) (P : LTheory.SymPoincare B.inv N) : (P.map e.inv).map e.hom = P := by
  change P.map (e.inv ≫ e.hom) = P
  rw [e.inv_hom_id]
  rfl

namespace HomotopyIsometry

private def ofMapHom (e : A ≅ B) {P : LTheory.SymPoincare A.inv N} {Q : LTheory.SymPoincare B.inv N}
    (h : SymPoincare.HomotopyIsometry (P.map e.hom) Q) : SymPoincare.HomotopyIsometry P (Q.map e.inv) :=
  (SymPoincare.HomotopyIsometry.ofEq' (map_hom_inv e P).symm).trans (h.map e.inv)

private def unmapSubIncl {U : ObjectProperty A} [LTheory.IsAdditiveSub U]
    {P Q : LTheory.SymPoincare (A.sub U).inv N}
    (e : SymPoincare.HomotopyIsometry (P.map (A.subIncl U)) (Q.map (A.subIncl U))) :
    SymPoincare.HomotopyIsometry P Q where
  f := LTheory.liftHom e.f
  g := LTheory.liftHom e.g
  f_kar := HomologicalComplex.hom_ext _ _ fun r ↦ ObjectProperty.hom_ext _
    (congrArg (fun φ ↦ φ.f r) e.f_kar)
  g_kar := HomologicalComplex.hom_ext _ _ fun r ↦ ObjectProperty.hom_ext _
    (congrArg (fun φ ↦ φ.f r) e.g_kar)
  fg := LTheory.liftHomotopy (LTheory.homotopyCongr e.fg (by ext r; rfl) rfl)
  gf := LTheory.liftHomotopy (LTheory.homotopyCongr e.gf (by ext r; rfl) rfl)
  conj := LTheory.liftHomotopy (LTheory.homotopyCongr e.conj (by ext r; rfl) (by ext r; rfl))

end HomotopyIsometry

end SymPoincare

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B) {N : ℤ}

private def symIsometry {P Q : LTheory.SymPoincare A.inv N} (e : P.HomotopyIsometry Q) :
    (L.sym P).HomotopyIsometry (L.sym Q) where
  f := L.map e.f
  g := L.map e.g
  f_kar := by rw [sym_p, sym_p, ← map_comp, ← map_comp, e.f_kar]
  g_kar := by rw [sym_p, sym_p, ← map_comp, ← map_comp, e.g_kar]
  fg := LTheory.homotopyCongr (L.htpy e.fg) (L.map_comp _ _) rfl
  gf := LTheory.homotopyCongr (L.htpy e.gf) (L.map_comp _ _) rfl
  conj := LTheory.homotopyCongr ((L.htpy e.conj).compLeft (L.θs N Q.C))
    (by simp only [sym_φ, assoc]; rw [θ_natural_assoc, map_comp, map_comp]) rfl

end LineData

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

lemma freeSym_map_p_f (D : LTheory.SymPoincare F.quot.inv (N + 1)) (r : ℤ) :
    ((((CZ.lineData F.quot).freeSym D).map F.czQuotIso.inv).p.f r) = 𝟙 _ := by
  simp

theorem nonempty_liftingPair_sym (D : LTheory.SymPoincare F.quot.inv (N + 1)) (hN : 0 ≤ N + 1) :
    Nonempty (F.cz.LiftingPair (((CZ.lineData F.quot).sym D).map F.czQuotIso.inv)) :=
  nonempty_liftingPair_of_isometric_free hN (fun r _ _ ↦ F.freeSym_map_p_f D r)
    (((CZ.lineData F.quot).freeSym D).map F.czQuotIso.inv).support
    ⟨((CZ.lineData F.quot).freeSymIsometry D).symm.map F.czQuotIso.inv⟩

end KaroubiFiltration

namespace KaroubiFiltration.LiftingPair

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} {D' : LTheory.SymPoincare F.quot.inv (N + 1)}
  (P : F.LiftingPair D')

private def line : F.cz.LiftingPair ((((CZ.lineData F.quot).sym D').neg).map F.czQuotIso.inv) where
  X := (CZ.lineData A).pair P.X
  mem := CZ.pair_bd_mem F P.X P.mem
  iso := LTheory.SymPoincare.HomotopyIsometry.ofMapHom F.czQuotIso
    ((CZ.pair_toQuot F P.X P.mem).some.trans ((CZ.lineData F.quot).symIsometry P.iso).neg)

@[simp] lemma line_X : P.line.X = (CZ.lineData A).pair P.X := rfl

private def lineBdIsometry :
    P.line.bd.HomotopyIsometry (((CZ.lineData F.sub).sym P.bd).map F.czSubIso.inv) :=
  LTheory.SymPoincare.HomotopyIsometry.unmapSubIncl ((CZ.lineHom F.incl).symMapIsometry P.bd)

lemma line_bdCls :
    LTheory.Lconc.map F.czSubIso.hom P.line.bdCls = LTheory.Lconc.tensorLine F.sub N P.bdCls := by
  rw [LTheory.Lconc.map_cls, LTheory.Lconc.tensorLine_cls,
    LTheory.Lconc.cls_eq_of_isometry (P.lineBdIsometry.map F.czSubIso.hom), LTheory.SymPoincare.map_inv_hom]

private def lineNeg : F.cz.LiftingPair (((CZ.lineData F.quot).sym D').map F.czQuotIso.inv) :=
  P.line.neg.ofIsometry (.ofEq' (by erw [LTheory.SymPoincare.map_neg, LTheory.SymPoincare.neg_neg]))

@[simp] lemma lineNeg_X : P.lineNeg.X = ((CZ.lineData A).pair P.X).neg := rfl

lemma lineNeg_bdCls :
    LTheory.Lconc.map F.czSubIso.hom P.lineNeg.bdCls = -LTheory.Lconc.tensorLine F.sub N P.bdCls := by
  change LTheory.Lconc.map F.czSubIso.hom P.line.neg.bdCls = _
  rw [neg_bdCls, map_neg, line_bdCls]

end KaroubiFiltration.LiftingPair

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

protected abbrev LiftingPairAt (j : ℕ) (D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)) :=
  (F.czIter j).LiftingPair (D.map (F.czIterQuotIso j).inv)

theorem nonempty_liftingPairAt_succ (j : ℕ) (D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1))
    (hN : 0 ≤ N + 1) :
    Nonempty (F.LiftingPairAt (j + 1) ((CZ.lineData (F.quot.czIter j)).sym D)) := by
  obtain ⟨P⟩ := (F.czIter j).nonempty_liftingPair_sym (D.map (F.czIterQuotIso j).inv) hN
  exact ⟨P.ofIsometry (((CZ.lineHom (F.czIterQuotIso j).inv).symMapIsometry D).map
    (F.czIter j).czQuotIso.inv)⟩

namespace LiftingPairAt

variable {F} {j : ℕ} {D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)} (P : F.LiftingPairAt j D)

protected abbrev bdClsAt : LTheory.Lconc (F.sub.czIter j) N := LTheory.Lconc.map (F.czIterSubIso j).hom P.bdCls

private abbrev sgnBdClsAt : LTheory.Lconc (F.sub.czIter j) N := (j : ℤ).negOnePow • P.bdClsAt

private def line : F.LiftingPairAt (j + 1) ((CZ.lineData (F.quot.czIter j)).sym D).neg :=
  (KaroubiFiltration.LiftingPair.line P).ofIsometry
    ((((CZ.lineHom (F.czIterQuotIso j).inv).symMapIsometry D).neg.trans
      (.ofEq' (LTheory.SymPoincare.map_neg _ _).symm)).map (F.czIter j).czQuotIso.inv)

lemma line_bdClsAt : P.line.bdClsAt = LTheory.Lconc.tensorLine (F.sub.czIter j) N P.bdClsAt := by
  change LTheory.Lconc.map ((F.czIter j).czSubIso.hom ≫ CZ.map (F.czIterSubIso j).hom)
    (KaroubiFiltration.LiftingPair.line P).bdCls = _
  rw [LTheory.Lconc.map_comp, AddMonoidHom.comp_apply, KaroubiFiltration.LiftingPair.line_bdCls, ← LTheory.Lconc.tensorLine_map]

private def lineNeg : F.LiftingPairAt (j + 1) ((CZ.lineData (F.quot.czIter j)).sym D) :=
  (KaroubiFiltration.LiftingPair.neg P.line).ofIsometry (.ofEq' (by erw [LTheory.SymPoincare.map_neg, LTheory.SymPoincare.neg_neg]))

lemma lineNeg_bdClsAt :
    P.lineNeg.bdClsAt = -LTheory.Lconc.tensorLine (F.sub.czIter j) N P.bdClsAt := by
  change LTheory.Lconc.map (F.czIterSubIso (j + 1)).hom (KaroubiFiltration.LiftingPair.neg P.line).bdCls = _
  erw [KaroubiFiltration.LiftingPair.neg_bdCls, map_neg, ← P.line_bdClsAt]

lemma lineNeg_sgnBdClsAt :
    P.lineNeg.sgnBdClsAt = LTheory.Lconc.tensorLine (F.sub.czIter j) N P.sgnBdClsAt := by
  dsimp only [sgnBdClsAt]; erw [lineNeg_bdClsAt, Nat.cast_succ, Int.negOnePow_succ, Units.neg_smul,
    smul_neg, neg_neg, Units.smul_def, Units.smul_def, map_zsmul]; rfl

lemma line_sgnBdClsAt :
    P.line.sgnBdClsAt = -LTheory.Lconc.tensorLine (F.sub.czIter j) N P.sgnBdClsAt := by
  dsimp only [sgnBdClsAt]; erw [line_bdClsAt, Nat.cast_succ, Int.negOnePow_succ, Units.neg_smul,
    Units.smul_def, Units.smul_def, map_zsmul]; rfl

end LiftingPairAt

end KaroubiFiltration

namespace SymPair

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

private def liftingPairAt (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    F.LiftingPairAt 0 (X.toQuot F hU) :=
  X.liftingPair F hU

lemma liftingPairAt_bdClsAt (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    (X.liftingPairAt F hU).bdClsAt = LTheory.Lconc.cls (X.bdLift F hU) := by
  change LTheory.Lconc.map (𝟙 _) _ = _
  rw [LTheory.Lconc.map_id]
  rfl

lemma liftingPairAt_sgnBdClsAt (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    (X.liftingPairAt F hU).sgnBdClsAt = LTheory.Lconc.cls (X.bdLift F hU) := by
  dsimp only [LTheory.KaroubiFiltration.LiftingPairAt.sgnBdClsAt]; erw [liftingPairAt_bdClsAt, Nat.cast_zero,
    Int.negOnePow_zero, one_smul]

lemma liftingPairAt_lineNeg_sgnBdClsAt (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    (X.liftingPairAt F hU).lineNeg.sgnBdClsAt =
      LTheory.Lconc.tensorLine F.sub N (LTheory.Lconc.cls (X.bdLift F hU)) := by
  erw [LTheory.KaroubiFiltration.LiftingPairAt.lineNeg_sgnBdClsAt, liftingPairAt_sgnBdClsAt]

end SymPair

namespace KaroubiFiltration

variable {A B : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B} {N : ℤ}
  (Φ : LTheory.FiltrationHom F F')

lemma czIterQuotIso_inv_comp_quot (j : ℕ) :
    (F.czIterQuotIso j).inv ≫ (Φ.czIter j).quot =
      CZ.mapIter j Φ.quot ≫ (F'.czIterQuotIso j).inv := by
  rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv, Φ.czIter_quot_comp_czIterQuotIso]

namespace LiftingPairAt

variable {j : ℕ} {D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)} (P : F.LiftingPairAt j D)

protected def map : F'.LiftingPairAt j (D.map (CZ.mapIter j Φ.quot)) :=
  (KaroubiFiltration.LiftingPair.map P (Φ.czIter j)).ofIsometry (.ofEq' (by
    change D.map ((F.czIterQuotIso j).inv ≫ (Φ.czIter j).quot) =
      D.map (CZ.mapIter j Φ.quot ≫ (F'.czIterQuotIso j).inv)
    rw [czIterQuotIso_inv_comp_quot]))

lemma map_bdClsAt : (P.map Φ).bdClsAt = LTheory.Lconc.map (CZ.mapIter j Φ.sub) P.bdClsAt := by
  change LTheory.Lconc.map (F'.czIterSubIso j).hom (KaroubiFiltration.LiftingPair.map P (Φ.czIter j)).bdCls = _
  rw [KaroubiFiltration.LiftingPair.map_bdCls, ← AddMonoidHom.comp_apply, ← LTheory.Lconc.map_comp,
    Φ.czIter_sub_comp_czIterSubIso, LTheory.Lconc.map_comp, AddMonoidHom.comp_apply]

lemma map_sgnBdClsAt : (P.map Φ).sgnBdClsAt = LTheory.Lconc.map (CZ.mapIter j Φ.sub) P.sgnBdClsAt := by
  dsimp only [sgnBdClsAt]; erw [map_bdClsAt, Units.smul_def, Units.smul_def, map_zsmul]; rfl

lemma line_map_bdClsAt : (P.map Φ).line.bdClsAt = (P.line.map Φ).bdClsAt := by
  rw [line_bdClsAt, map_bdClsAt, LTheory.Lconc.tensorLine_map]; symm; exact (map_bdClsAt Φ P.line).trans (congrArg (LTheory.Lconc.map _) P.line_bdClsAt)

lemma lineNeg_map_bdClsAt : (P.map Φ).lineNeg.bdClsAt = (P.lineNeg.map Φ).bdClsAt := by
  rw [lineNeg_bdClsAt, map_bdClsAt, LTheory.Lconc.tensorLine_map, ← map_neg]; symm; exact (map_bdClsAt Φ P.lineNeg).trans (congrArg (LTheory.Lconc.map _) P.lineNeg_bdClsAt)

end LiftingPairAt

end KaroubiFiltration

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Bdry
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

namespace SymPoincare.HomotopyIsometry

variable {V : Type*} [Category V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}
  {P P' Q Q' : LTheory.SymPoincare J N}

protected def sum (e : P.HomotopyIsometry P') (e' : Q.HomotopyIsometry Q')
    (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) (b' : ∀ r, BinaryBicone (P'.C.X r) (Q'.C.X r)) :
    (P.sum Q b).HomotopyIsometry (P'.sum Q' b') where
  f := LTheory.sumFst b ≫ e.f ≫ LTheory.sumInl b' + LTheory.sumSnd b ≫ e'.f ≫ LTheory.sumInr b'
  g := LTheory.sumFst b' ≫ e.g ≫ LTheory.sumInl b + LTheory.sumSnd b' ≫ e'.g ≫ LTheory.sumInr b
  f_kar := by simp [add_comp, comp_add]
  g_kar := by simp [add_comp, comp_add]
  fg := LTheory.homotopyCongr (((e.fg.compLeft (LTheory.sumFst b)).compRight (LTheory.sumInl b)).add
      ((e'.fg.compLeft (LTheory.sumSnd b)).compRight (LTheory.sumInr b))) (by simp [add_comp, comp_add])
    (by simp)
  gf := LTheory.homotopyCongr (((e.gf.compLeft (LTheory.sumFst b')).compRight (LTheory.sumInl b')).add
      ((e'.gf.compLeft (LTheory.sumSnd b')).compRight (LTheory.sumInr b'))) (by simp [add_comp, comp_add])
    (by simp)
  conj := LTheory.homotopyCongr (((e.conj.compLeft (Compression.dualHom J N (LTheory.sumInl b'))).compRight (LTheory.sumInl b')).add
      ((e'.conj.compLeft (Compression.dualHom J N (LTheory.sumInr b'))).compRight (LTheory.sumInr b')))
    (by simp [add_comp, comp_add, dualHom_comp])
    (by simp)

end SymPoincare.HomotopyIsometry

namespace PairSum

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {J : Compression.StrictInvolution V} {N : ℤ} {P Q : LTheory.SymPoincare J N} (X : LTheory.PairOn P) (Z : LTheory.PairOn Q)
  (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))

lemma relTop_δφ (r : ℤ) :
    LTheory.relTop (PairSum.δφ X Z b) r =
      J.star ((LTheory.sumInl (PairSum.bD X Z)).f (N + 1 - r)) ≫ LTheory.relTop X.δφ r ≫ (LTheory.sumInl (PairSum.bD X Z)).f r +
        J.star ((LTheory.sumInr (PairSum.bD X Z)).f (N + 1 - r)) ≫ LTheory.relTop Z.δφ r ≫ (LTheory.sumInr (PairSum.bD X Z)).f r := by
  simp only [LTheory.relTop, δφ_hom, Homotopy.compLeft_hom, Homotopy.compRight_hom, dualHom_f, comp_add,
    star_f_XIsoOfEq_assoc, assoc]

end PairSum

namespace SymPair

variable {A : LTheory.InvCat} {N : ℤ}

protected def sum (X Z : LTheory.SymPair A.inv N) (b : ∀ r, BinaryBicone (X.bd.C.X r) (Z.bd.C.X r)) :
    LTheory.SymPair A.inv N :=
  (X.toPairOn.sum Z.toPairOn b).toPair

@[simp]
lemma sum_bd (X Z : LTheory.SymPair A.inv N) (b : ∀ r, BinaryBicone (X.bd.C.X r) (Z.bd.C.X r)) :
    (X.sum Z b).bd = X.bd.sum Z.bd b := rfl

variable (F : LTheory.KaroubiFiltration A)

private abbrev quotSumBicone (X Z : LTheory.SymPair A.inv N) (r : ℤ) :
    BinaryBicone (F.proj.F.obj (X.D.X r)) (F.proj.F.obj (Z.D.X r)) :=
  F.proj.F.mapBinaryBicone (PairSum.bD X.toPairOn Z.toPairOn r)

private def toQuotSumIsometry (X Z : LTheory.SymPair A.inv N) (b : ∀ r, BinaryBicone (X.bd.C.X r) (Z.bd.C.X r))
    (hX : ∀ r, F.U (X.bd.C.X r)) (hZ : ∀ r, F.U (Z.bd.C.X r))
    (hS : ∀ r, F.U ((X.sum Z b).bd.C.X r)) :
    ((X.sum Z b).toQuot F hS).HomotopyIsometry
      ((X.toQuot F hX).sum (Z.toQuot F hZ) (quotSumBicone F X Z)) :=
  .ofIso (Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun r r' _ ↦ by
      simp only [Iso.refl_hom, id_comp, comp_id, LTheory.SymPoincare.sum_C, sumComplex_d,
        closedOfIsZero_C, map_D, quotSumBicone, Functor.mapBinaryBicone_fst,
        Functor.mapBinaryBicone_inl, Functor.mapBinaryBicone_snd, Functor.mapBinaryBicone_inr,
        Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp]
      exact (id_comp _).trans (comp_id _).symm))
    (by
      ext r
      simp only [Iso.refl_hom, comp_f, Hom.isoOfComponents_hom_f, id_comp, comp_id,
        LTheory.SymPoincare.sum_p, closedOfIsZero_p, map_pD, add_f_apply, sumFst_f, sumInl_f, sumSnd_f,
        sumInr_f, quotSumBicone, Functor.mapBinaryBicone_fst, Functor.mapBinaryBicone_inl,
        Functor.mapBinaryBicone_snd, Functor.mapBinaryBicone_inr, LTheory.InvFunctor.mapH,
        Functor.mapHomologicalComplex_map_f, ← Functor.map_comp]
      exact (id_comp _).trans (comp_id _).symm)
    (by
      ext r
      simp only [comp_f, Hom.isoOfComponents_hom_f, Iso.refl_hom, dualHom_f,
        LTheory.SymPoincare.sum_φ, toClosed_φ_f, add_f_apply, sumInl_f, sumInr_f, quotSumBicone,
        Functor.mapBinaryBicone_inl, Functor.mapBinaryBicone_inr]
      erw [F.quot.inv.star_id, id_comp, comp_id]
      rw [show (X.sum Z b).top r = LTheory.relTop (PairSum.δφ X.toPairOn Z.toPairOn b) r from rfl,
        PairSum.relTop_δφ]
      simp only [Functor.map_add, Functor.map_comp, F.proj.map_star]; rfl)

private abbrev subSumBicone (X Z : LTheory.SymPair A.inv N) (b : ∀ r, BinaryBicone (X.bd.C.X r) (Z.bd.C.X r))
    (hX : ∀ r, F.U (X.bd.C.X r)) (hZ : ∀ r, F.U (Z.bd.C.X r))
    (hS : ∀ r, F.U ((X.sum Z b).bd.C.X r)) (r : ℤ) :
    BinaryBicone ((X.bdLift F hX).C.X r) ((Z.bdLift F hZ).C.X r) :=
  LTheory.subBicone F.U (b r) (hS r)

lemma bdLift_sum (X Z : LTheory.SymPair A.inv N) (b : ∀ r, BinaryBicone (X.bd.C.X r) (Z.bd.C.X r))
    (hX : ∀ r, F.U (X.bd.C.X r)) (hZ : ∀ r, F.U (Z.bd.C.X r))
    (hS : ∀ r, F.U ((X.sum Z b).bd.C.X r)) :
    (X.sum Z b).bdLift F hS =
      (X.bdLift F hX).sum (Z.bdLift F hZ) (subSumBicone F X Z b hX hZ hS) := rfl

end SymPair

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B) {N : ℤ}

lemma sym_neg (P : LTheory.SymPoincare A.inv N) : L.sym P.neg = (L.sym P).neg :=
  LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq (by
    rw [sym_φ, LTheory.SymPoincare.neg_φ, LTheory.SymPoincare.neg_φ, sym_φ, map_neg, comp_neg]))

end LineData

namespace KaroubiFiltration.LiftingPair

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} {D₁ D₂ : LTheory.SymPoincare F.quot.inv (N + 1)}
  (P₁ : F.LiftingPair D₁) (P₂ : F.LiftingPair D₂)

private abbrev bdBicone (r : ℤ) : BinaryBicone (P₁.X.bd.C.X r) (P₂.X.bd.C.X r) :=
  (LTheory.Lconc.ub P₁.X.bd P₂.X.bd r).toBinaryBicone

lemma sum_mem (r : ℤ) : F.U ((P₁.X.sum P₂.X (bdBicone P₁ P₂)).bd.C.X r) :=
  haveI := F.additive
  LTheory.IsAdditiveSub.biprod_mem _ (LTheory.Lconc.ub P₁.X.bd P₂.X.bd r).isBilimit (P₁.mem r) (P₂.mem r)

protected def sum (c : ∀ r, BinaryBicone (D₁.C.X r) (D₂.C.X r)) : F.LiftingPair (D₁.sum D₂ c) where
  X := P₁.X.sum P₂.X (bdBicone P₁ P₂)
  mem := sum_mem P₁ P₂
  iso := (LTheory.SymPair.toQuotSumIsometry F P₁.X P₂.X _ P₁.mem P₂.mem (sum_mem P₁ P₂)).trans
    (LTheory.SymPoincare.HomotopyIsometry.sum P₁.iso P₂.iso _ c)

lemma sum_bdCls (c : ∀ r, BinaryBicone (D₁.C.X r) (D₂.C.X r)) :
    (P₁.sum P₂ c).bdCls = P₁.bdCls + P₂.bdCls := by
  change LTheory.Lconc.cls ((P₁.X.sum P₂.X (bdBicone P₁ P₂)).bdLift F (sum_mem P₁ P₂)) = _
  rw [LTheory.SymPair.bdLift_sum F _ _ _ P₁.mem P₂.mem, LTheory.Lconc.cls_sum]

end KaroubiFiltration.LiftingPair

namespace KaroubiFiltration.LiftingPairAt

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} {j : ℕ}

private def ofIsometryAt {D D' : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)} (P : F.LiftingPairAt j D)
    (e : D.HomotopyIsometry D') : F.LiftingPairAt j D' :=
  KaroubiFiltration.LiftingPair.ofIsometry P (e.map (F.czIterQuotIso j).inv)

@[simp]
lemma ofIsometryAt_bdClsAt {D D' : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)}
    (P : F.LiftingPairAt j D) (e : D.HomotopyIsometry D') :
    (P.ofIsometryAt e).bdClsAt = P.bdClsAt := rfl

@[simp]
lemma ofIsometryAt_sgnBdClsAt {D D' : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)}
    (P : F.LiftingPairAt j D) (e : D.HomotopyIsometry D') :
    (P.ofIsometryAt e).sgnBdClsAt = P.sgnBdClsAt := rfl

private def negAt {D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)} (P : F.LiftingPairAt j D) :
    F.LiftingPairAt j D.neg :=
  (KaroubiFiltration.LiftingPair.neg P).ofIsometry (.ofEq' (LTheory.SymPoincare.map_neg _ _).symm)

@[simp]
lemma negAt_bdClsAt {D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)} (P : F.LiftingPairAt j D) :
    P.negAt.bdClsAt = -P.bdClsAt := by
  change LTheory.Lconc.map (F.czIterSubIso j).hom (KaroubiFiltration.LiftingPair.neg P).bdCls = _
  rw [KaroubiFiltration.LiftingPair.neg_bdCls, map_neg]

private def sumAt {D₁ D₂ : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)} (P₁ : F.LiftingPairAt j D₁)
    (P₂ : F.LiftingPairAt j D₂) (c : ∀ r, BinaryBicone (D₁.C.X r) (D₂.C.X r)) :
    F.LiftingPairAt j (D₁.sum D₂ c) :=
  (KaroubiFiltration.LiftingPair.sum P₁ P₂ fun r ↦ (F.czIterQuotIso j).inv.F.mapBinaryBicone (c r)).ofIsometry
    (LTheory.SymPoincare.mapSum (F.czIterQuotIso j).inv D₁ D₂ c).symm

@[simp]
lemma sumAt_bdClsAt {D₁ D₂ : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)}
    (P₁ : F.LiftingPairAt j D₁) (P₂ : F.LiftingPairAt j D₂)
    (c : ∀ r, BinaryBicone (D₁.C.X r) (D₂.C.X r)) :
    (P₁.sumAt P₂ c).bdClsAt = P₁.bdClsAt + P₂.bdClsAt := by
  change LTheory.Lconc.map (F.czIterSubIso j).hom
    (KaroubiFiltration.LiftingPair.sum P₁ P₂ fun r ↦ (F.czIterQuotIso j).inv.F.mapBinaryBicone (c r)).bdCls = _
  erw [KaroubiFiltration.LiftingPair.sum_bdCls, map_add]

end KaroubiFiltration.LiftingPairAt

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

protected def LiftingPairNull : Prop :=
  ∀ (k : ℕ) {N : ℤ} (D : LTheory.SymPoincare (F.quot.czIter k).inv (N + 1)), 0 ≤ N + 1 →
    LTheory.NullCobordant D →
    ∀ (P : F.LiftingPairAt (k + 1) ((CZ.lineData (F.quot.czIter k)).sym D)) (n : ℤ)
      (h : N + 1 = n + ((k + 1 : ℕ) : ℤ)), LTheory.Lmodel.ofDeg F.sub n (k + 1) h P.bdClsAt = 0

variable {F}

namespace LiftingPairNull

variable (hF : F.LiftingPairNull) {n : ℤ} {k : ℕ}
include hF

lemma of_bdClsAt {D : LTheory.SymPoincare (F.quot.czIter k).inv (LTheory.Lmodel.deg n k + 1)}
    (hN : 0 ≤ LTheory.Lmodel.deg n k + 1) (hD : LTheory.NullCobordant D)
    (P : F.LiftingPairAt (k + 1) ((CZ.lineData (F.quot.czIter k)).sym D)) :
    LTheory.Lmodel.of F.sub n (k + 1) P.bdClsAt = 0 :=
  hF k D hN hD P n (by rw [LTheory.Lmodel.deg_eq]; push_cast; ring)

lemma of_bdClsAt_eq {D : LTheory.SymPoincare (F.quot.czIter k).inv (LTheory.Lmodel.deg n k + 1)}
    (hN : 0 ≤ LTheory.Lmodel.deg n k + 1)
    (P₁ P₂ : F.LiftingPairAt (k + 1) ((CZ.lineData (F.quot.czIter k)).sym D)) :
    LTheory.Lmodel.of F.sub n (k + 1) P₁.bdClsAt = LTheory.Lmodel.of F.sub n (k + 1) P₂.bdClsAt := by
  let L := CZ.lineData (F.quot.czIter k)
  let b : ∀ r, BinaryBicone (D.C.X r) (D.neg.C.X r) :=
    fun r ↦ (LTheory.Lconc.ub D D.neg r).toBinaryBicone
  let c : ∀ r, BinaryBicone ((L.sym D).C.X r) ((L.sym D.neg).C.X r) :=
    fun r ↦ (LTheory.Lconc.ub (L.sym D) (L.sym D.neg) r).toBinaryBicone
  let P₂' : F.LiftingPairAt (k + 1) (L.sym D.neg) :=
    P₂.negAt.ofIsometryAt (.ofEq' (L.sym_neg D).symm)
  let Q : F.LiftingPairAt (k + 1) (L.sym (D.sum D.neg b)) :=
    (P₁.sumAt P₂' c).ofIsometryAt (L.symSumIsometry D D.neg b c).symm
  have h := hF.of_bdClsAt hN (D.nullCobordant_sum_neg_self b) Q
  have hQ : Q.bdClsAt = P₁.bdClsAt + -P₂.bdClsAt :=
    (KaroubiFiltration.LiftingPairAt.ofIsometryAt_bdClsAt _ _).trans <|
      (KaroubiFiltration.LiftingPairAt.sumAt_bdClsAt P₁ P₂' c).trans <|
        congrArg (P₁.bdClsAt + ·) <|
          (KaroubiFiltration.LiftingPairAt.ofIsometryAt_bdClsAt _ _).trans P₂.negAt_bdClsAt
  rw [hQ, map_add, map_neg] at h
  exact add_neg_eq_zero.mp h

lemma of_sgnBdClsAt_eq {D : LTheory.SymPoincare (F.quot.czIter k).inv (LTheory.Lmodel.deg n k + 1)}
    (hN : 0 ≤ LTheory.Lmodel.deg n k + 1)
    (P₁ P₂ : F.LiftingPairAt (k + 1) ((CZ.lineData (F.quot.czIter k)).sym D)) :
    LTheory.Lmodel.of F.sub n (k + 1) P₁.sgnBdClsAt = LTheory.Lmodel.of F.sub n (k + 1) P₂.sgnBdClsAt := by
  rw [KaroubiFiltration.LiftingPairAt.sgnBdClsAt, KaroubiFiltration.LiftingPairAt.sgnBdClsAt, Units.smul_def, Units.smul_def,
    map_zsmul, map_zsmul, hF.of_bdClsAt_eq hN P₁ P₂]

end LiftingPairNull

variable (F) in

private def bdVal (n : ℤ) (k : ℕ) (D : LTheory.SymPoincare (F.quot.czIter k).inv (LTheory.Lmodel.deg n k + 1)) :
    LTheory.Lmodel F.sub n :=
  if hN : 0 ≤ LTheory.Lmodel.deg n k + 1 then
    LTheory.Lmodel.of F.sub n (k + 1) (F.nonempty_liftingPairAt_succ k D hN).some.sgnBdClsAt
  else 0

variable {n : ℤ} {k : ℕ}

lemma bdVal_eq (hF : F.LiftingPairNull)
    {D : LTheory.SymPoincare (F.quot.czIter k).inv (LTheory.Lmodel.deg n k + 1)} (hN : 0 ≤ LTheory.Lmodel.deg n k + 1)
    (P : F.LiftingPairAt (k + 1) ((CZ.lineData (F.quot.czIter k)).sym D)) :
    F.bdVal n k D = LTheory.Lmodel.of F.sub n (k + 1) P.sgnBdClsAt := by
  rw [bdVal, dif_pos hN]
  exact hF.of_sgnBdClsAt_eq hN _ P

lemma bdVal_of_neg {D : LTheory.SymPoincare (F.quot.czIter k).inv (LTheory.Lmodel.deg n k + 1)}
    (hN : LTheory.Lmodel.deg n k + 1 < 0) : F.bdVal n k D = 0 := by
  rw [bdVal, dif_neg (not_le.mpr hN)]

lemma bdVal_sum (hF : F.LiftingPairNull) (D₁ D₂ : LTheory.SymPoincare (F.quot.czIter k).inv
    (LTheory.Lmodel.deg n k + 1)) (c : ∀ r, BinaryBicone (D₁.C.X r) (D₂.C.X r)) :
    F.bdVal n k (D₁.sum D₂ c) = F.bdVal n k D₁ + F.bdVal n k D₂ := by
  by_cases hN : 0 ≤ LTheory.Lmodel.deg n k + 1
  · obtain ⟨P₁⟩ := F.nonempty_liftingPairAt_succ k D₁ hN
    obtain ⟨P₂⟩ := F.nonempty_liftingPairAt_succ k D₂ hN
    let L := CZ.lineData (F.quot.czIter k)
    let c' : ∀ r, BinaryBicone ((L.sym D₁).C.X r) ((L.sym D₂).C.X r) :=
      fun r ↦ (LTheory.Lconc.ub (L.sym D₁) (L.sym D₂) r).toBinaryBicone
    let Q : F.LiftingPairAt (k + 1) (L.sym (D₁.sum D₂ c)) :=
      (P₁.sumAt P₂ c').ofIsometryAt (L.symSumIsometry D₁ D₂ c c').symm
    rw [bdVal_eq hF hN Q, bdVal_eq hF hN P₁, bdVal_eq hF hN P₂, ← map_add]
    congr 1
    change _ • Q.bdClsAt = _ • P₁.bdClsAt + _ • P₂.bdClsAt
    rw [(KaroubiFiltration.LiftingPairAt.ofIsometryAt_bdClsAt (P₁.sumAt P₂ c') _).trans (KaroubiFiltration.LiftingPairAt.sumAt_bdClsAt P₁ P₂ c'), smul_add]
  · rw [bdVal_of_neg (not_le.mp hN), bdVal_of_neg (not_le.mp hN), bdVal_of_neg (not_le.mp hN),
      add_zero]

lemma bdVal_eq_zero (hF : F.LiftingPairNull)
    {D : LTheory.SymPoincare (F.quot.czIter k).inv (LTheory.Lmodel.deg n k + 1)} (hD : LTheory.NullCobordant D) :
    F.bdVal n k D = 0 := by
  by_cases hN : 0 ≤ LTheory.Lmodel.deg n k + 1
  · obtain ⟨P⟩ := F.nonempty_liftingPairAt_succ k D hN
    rw [bdVal_eq hF hN P, KaroubiFiltration.LiftingPairAt.sgnBdClsAt, Units.smul_def, map_zsmul,
      hF.of_bdClsAt hN hD P, smul_zero]
  · exact bdVal_of_neg (not_le.mp hN)

variable (F) in

private def bdLevel (hF : F.LiftingPairNull) (n : ℤ) (k : ℕ) :
    LTheory.Lconc (F.quot.czIter k) (LTheory.Lmodel.deg n k + 1) →+ LTheory.Lmodel F.sub n :=
  LTheory.Lconc.lift (F.bdVal n k) (fun P Q _ ↦ bdVal_sum hF P Q _) (fun _ hP ↦ bdVal_eq_zero hF hP)

@[simp]
lemma bdLevel_cls (hF : F.LiftingPairNull)
    (D : LTheory.SymPoincare (F.quot.czIter k).inv (LTheory.Lmodel.deg n k + 1)) :
    F.bdLevel hF n k (LTheory.Lconc.cls D) = F.bdVal n k D :=
  LTheory.Lconc.lift_cls _ _ _ D

lemma bdLevel_tensorLine (hF : F.LiftingPairNull)
    (x : LTheory.Lconc (F.quot.czIter k) (LTheory.Lmodel.deg n k + 1)) :
    F.bdLevel hF n (k + 1) (LTheory.Lconc.tensorLine (F.quot.czIter k) (LTheory.Lmodel.deg n k + 1) x) =
      F.bdLevel hF n k x := by
  by_cases hN : 0 ≤ LTheory.Lmodel.deg n k + 1
  · obtain ⟨D, rfl⟩ := LTheory.Lconc.cls_surjective x
    obtain ⟨P⟩ := F.nonempty_liftingPairAt_succ k D hN
    have hN' : 0 ≤ LTheory.Lmodel.deg n (k + 1) + 1 := by rw [LTheory.Lmodel.deg_succ]; omega
    rw [LTheory.Lconc.tensorLine_cls, bdLevel_cls, bdLevel_cls, bdVal_eq hF hN P,
      bdVal_eq hF hN' P.lineNeg, KaroubiFiltration.LiftingPairAt.lineNeg_sgnBdClsAt]
    exact LTheory.Lmodel.of_tensorLine (k + 1) P.sgnBdClsAt
  · obtain ⟨D, rfl⟩ := LTheory.Lconc.cls_surjective x
    rw [LTheory.Lconc.cls_eq_zero_of_neg (not_le.mp hN) D, map_zero, map_zero, map_zero]

variable (F) in

private def bdLevelDeg (hF : F.LiftingPairNull) (n : ℤ) (k : ℕ) :
    LTheory.Lconc (F.quot.czIter k) (LTheory.Lmodel.deg (n + 1) k) →+ LTheory.Lmodel F.sub n :=
  (F.bdLevel hF n k).comp (LTheory.Lconc.castDeg (LTheory.Lmodel.deg_add n 1 k)).toAddMonoidHom

lemma bdLevelDeg_apply (hF : F.LiftingPairNull) (x : LTheory.Lconc (F.quot.czIter k)
    (LTheory.Lmodel.deg (n + 1) k)) :
    F.bdLevelDeg hF n k x = F.bdLevel hF n k (LTheory.Lconc.castDeg (LTheory.Lmodel.deg_add n 1 k) x) := rfl

lemma bdLevelDeg_tensorLine (hF : F.LiftingPairNull)
    (x : LTheory.Lconc (F.quot.czIter k) (LTheory.Lmodel.deg (n + 1) k)) :
    F.bdLevelDeg hF n (k + 1) (LTheory.Lconc.tensorLine (F.quot.czIter k) (LTheory.Lmodel.deg (n + 1) k) x) =
      F.bdLevelDeg hF n k x :=
  (congrArg (F.bdLevel hF n (k + 1))
    (LTheory.Lconc.tensorLine_castDeg (LTheory.Lmodel.deg_add n 1 k) x).symm).trans (bdLevel_tensorLine hF _)

end KaroubiFiltration

namespace Lmodel

variable {A B : LTheory.InvCat}

private def bdry (F : LTheory.KaroubiFiltration A) (hF : F.LiftingPairNull) (n : ℤ) :
    LTheory.Lmodel F.quot (n + 1) →+ LTheory.Lmodel F.sub n :=
  Lmodel.lift F.quot (n + 1) (F.bdLevelDeg hF n) fun _ x ↦ F.bdLevelDeg_tensorLine hF x

variable {F : LTheory.KaroubiFiltration A} (hF : F.LiftingPairNull)

@[simp]
lemma bdry_of (n : ℤ) (k : ℕ) (x : LTheory.Lconc (F.quot.czIter k) (Lmodel.deg (n + 1) k)) :
    bdry F hF n (Lmodel.of F.quot (n + 1) k x) =
      F.bdLevel hF n k (LTheory.Lconc.castDeg (deg_add n 1 k) x) :=
  lift_of _ _ k x

theorem bdry_ofDeg_cls {n : ℤ} {k : ℕ} {N : ℤ} (hNk : N = n + k)
    (D : LTheory.SymPoincare (F.quot.czIter k).inv (N + 1)) (hN : 0 ≤ N + 1)
    (P : F.LiftingPairAt (k + 1) ((CZ.lineData (F.quot.czIter k)).sym D)) :
    bdry F hF n (Lmodel.ofDeg F.quot (n + 1) k (by rw [hNk]; ring) (LTheory.Lconc.cls D)) =
      Lmodel.ofDeg F.sub n (k + 1) (by rw [hNk]; push_cast; ring) P.sgnBdClsAt := by
  obtain rfl : N = Lmodel.deg n k := hNk.trans (deg_eq n k).symm
  rw [ofDeg_apply, bdry_of, LTheory.Lconc.castDeg_castDeg]
  exact (F.bdLevel_cls hF D).trans (F.bdVal_eq hF hN P)

variable {F' : LTheory.KaroubiFiltration B} (hF' : F'.LiftingPairNull) (Φ : LTheory.FiltrationHom F F')

include hF hF' in

lemma bdLevel_map (n : ℤ) (k : ℕ) (y : LTheory.Lconc (F.quot.czIter k) (Lmodel.deg n k + 1)) :
    F'.bdLevel hF' n k (LTheory.Lconc.map (CZ.mapIter k Φ.quot) y) =
      Lmodel.map Φ.sub n (F.bdLevel hF n k y) := by
  obtain ⟨D, rfl⟩ := LTheory.Lconc.cls_surjective y
  by_cases hN : 0 ≤ Lmodel.deg n k + 1
  · obtain ⟨P⟩ := F.nonempty_liftingPairAt_succ k D hN
    have hP' : ((P.map Φ).ofIsometryAt ((CZ.lineHom (CZ.mapIter k Φ.quot)).symMapIsometry D).symm).sgnBdClsAt =
        LTheory.Lconc.map (CZ.mapIter (k + 1) Φ.sub) P.sgnBdClsAt :=
      (LTheory.KaroubiFiltration.LiftingPairAt.ofIsometryAt_sgnBdClsAt _ _).trans
        (LTheory.KaroubiFiltration.LiftingPairAt.map_sgnBdClsAt Φ P)
    rw [LTheory.Lconc.map_cls, LTheory.KaroubiFiltration.bdLevel_cls, LTheory.KaroubiFiltration.bdLevel_cls,
      F'.bdVal_eq (D := D.map (CZ.mapIter k Φ.quot)) hF' hN ((P.map Φ).ofIsometryAt
        ((CZ.lineHom (CZ.mapIter k Φ.quot)).symMapIsometry D).symm),
      F.bdVal_eq hF hN P, map_of]
    exact congrArg (Lmodel.of F'.sub n (k + 1)) hP'
  · rw [LTheory.Lconc.cls_eq_zero_of_neg (not_le.mp hN) D, map_zero, map_zero, map_zero, map_zero]

include hF hF' in

theorem bdry_natural (n : ℤ) :
    (bdry F' hF' n).comp (Lmodel.map Φ.quot (n + 1)) = (Lmodel.map Φ.sub n).comp (bdry F hF n) :=
  hom_ext fun k x ↦ by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, map_of, bdry_of, bdry_of,
      ← LTheory.Lconc.map_castDeg]
    exact bdLevel_map hF hF' Φ n k _

private def bsign : ℤ → ℤˣ := fun _ ↦ 1

include hF in

theorem bdry_pair {N : ℤ} (X : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (X.bd.C.X r)) :
    bdry F hF N (Lmodel.cls F.quot (N + 1) (LTheory.Lconc.cls (X.toQuot F hU))) =
      bsign N • Lmodel.cls F.sub N (LTheory.Lconc.cls (X.bdLift F hU)) := by
  rw [bsign, one_smul, cls_eq_of, bdry_of]
  change F.bdLevel hF N 0 (LTheory.Lconc.cls (X.toQuot F hU)) = _
  rw [LTheory.KaroubiFiltration.bdLevel_cls]
  by_cases hN : 0 ≤ N + 1
  · rw [F.bdVal_eq (n := N) (k := 0) hF hN (X.liftingPairAt F hU).lineNeg,
      LTheory.SymPair.liftingPairAt_lineNeg_sgnBdClsAt, cls_eq_of]
    exact of_tensorLine (A := F.sub) (n := N) 0 (LTheory.Lconc.cls (X.bdLift F hU))
  · rw [F.bdVal_of_neg (n := N) (k := 0) (not_le.mp hN), LTheory.Lconc.cls_eq_zero_of_neg (by omega),
      map_zero]

end Lmodel

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

private def LiftingPairUnique : Prop :=
  ∀ (k : ℕ) {N : ℤ} (D₁ D₂ : LTheory.SymPoincare (F.quot.czIter k).inv (N + 1)), 0 ≤ N + 1 →
    LTheory.Lconc.cls D₁ = LTheory.Lconc.cls D₂ →
    ∀ (P₁ : F.LiftingPairAt (k + 1) ((CZ.lineData (F.quot.czIter k)).sym D₁))
      (P₂ : F.LiftingPairAt (k + 1) ((CZ.lineData (F.quot.czIter k)).sym D₂)) (n : ℤ)
      (h : N + 1 = n + ((k + 1 : ℕ) : ℤ)),
      LTheory.Lmodel.ofDeg F.sub n (k + 1) h P₁.bdClsAt = LTheory.Lmodel.ofDeg F.sub n (k + 1) h P₂.bdClsAt

variable {F}

theorem LiftingPairNull.unique (hF : F.LiftingPairNull) : F.LiftingPairUnique := by
  intro k N D₁ D₂ hN h₁₂ P₁ P₂ n h
  obtain rfl : N = LTheory.Lmodel.deg n k := by rw [LTheory.Lmodel.deg_eq]; push_cast at h; omega
  have e : LTheory.Lmodel.of F.sub n (k + 1) P₁.sgnBdClsAt = LTheory.Lmodel.of F.sub n (k + 1) P₂.sgnBdClsAt := by
    rw [← F.bdVal_eq hF hN P₁, ← F.bdVal_eq hF hN P₂, ← F.bdLevel_cls hF, ← F.bdLevel_cls hF, h₁₂]
  rw [KaroubiFiltration.LiftingPairAt.sgnBdClsAt, KaroubiFiltration.LiftingPairAt.sgnBdClsAt, Units.smul_def, Units.smul_def,
    map_zsmul, map_zsmul, ← Units.smul_def, ← Units.smul_def, smul_left_cancel_iff] at e
  exact e

theorem LiftingPairUnique.null (hF : F.LiftingPairUnique) : F.LiftingPairNull := by
  intro k N D hN hD P n h
  let L := CZ.lineData (F.quot.czIter k)
  let c : ∀ r, BinaryBicone (D.C.X r) (D.C.X r) := fun r ↦ (LTheory.Lconc.ub D D r).toBinaryBicone
  let c' : ∀ r, BinaryBicone ((L.sym D).C.X r) ((L.sym D).C.X r) :=
    fun r ↦ (LTheory.Lconc.ub (L.sym D) (L.sym D) r).toBinaryBicone
  let Q : F.LiftingPairAt (k + 1) (L.sym (D.sum D c)) :=
    (P.sumAt P c').ofIsometryAt (L.symSumIsometry D D c c').symm
  have hD0 : LTheory.Lconc.cls D = 0 := LTheory.Lconc.cls_eq_zero hD
  have e := hF k D (D.sum D c) hN (by rw [LTheory.Lconc.cls_sum, hD0, add_zero]) P Q n h
  have hQ : Q.bdClsAt = P.bdClsAt + P.bdClsAt :=
    (KaroubiFiltration.LiftingPairAt.ofIsometryAt_bdClsAt _ _).trans (KaroubiFiltration.LiftingPairAt.sumAt_bdClsAt P P c')
  rw [hQ, map_add] at e
  exact left_eq_add.mp e

theorem liftingPairUnique_iff : F.LiftingPairUnique ↔ F.LiftingPairNull :=
  ⟨LiftingPairUnique.null, KaroubiFiltration.LiftingPairNull.unique⟩

end KaroubiFiltration

protected def LiftingPairNullAll : Prop :=
  ∀ (A : LTheory.InvCat) (F : LTheory.KaroubiFiltration A), F.LiftingPairNull

namespace Lmodel

variable (hL : LTheory.LiftingPairNullAll)

private def bdryAll {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (n : ℤ) :
    LTheory.Lmodel F.quot (n + 1) →+ LTheory.Lmodel F.sub n :=
  bdry F (hL A F) n

theorem bdryAll_natural {A B : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B}
    (Φ : LTheory.FiltrationHom F F') (n : ℤ) :
    (bdryAll hL F' n).comp (Lmodel.map Φ.quot (n + 1)) = (Lmodel.map Φ.sub n).comp (bdryAll hL F n) :=
  bdry_natural (hL A F) (hL B F') Φ n

theorem bdryAll_pair {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ} (X : LTheory.SymPair A.inv N)
    (hU : ∀ r, F.U (X.bd.C.X r)) :
    bdryAll hL F N (Lmodel.cls F.quot (N + 1) (LTheory.Lconc.cls (X.toQuot F hU))) =
      bsign N • Lmodel.cls F.sub N (LTheory.Lconc.cls (X.bdLift F hU)) :=
  bdry_pair (hL A F) X hU

end Lmodel

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Exact
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

section KarSplitQuot

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {K M Q : ChainComplex A ℤ} {eK : K ⟶ K}
  {eM : M ⟶ M} {eQ : Q ⟶ Q} {i : K ⟶ M} {q : M ⟶ Q}

lemma KarSplit.factorsThrough_comm (S : LTheory.KarSplit eK eM eQ i q) (heK : eK ≫ eK = eK)
    (heM : eM ≫ eM = eM) (hQ : ∀ n, F.U (Q.X n)) (a b : ℤ) :
    LTheory.FactorsThrough F.U (S.t a ≫ K.d a b - M.d a b ≫ S.t b) := by
  have htK (n : ℤ) : S.t n ≫ eK.f n = S.t n := by
    conv_lhs => rw [← S.t_kar n]
    rw [assoc, assoc, ← comp_f, heK, S.t_kar]
  have htM (n : ℤ) : eM.f n ≫ S.t n = S.t n := by
    conv_lhs => rw [← S.t_kar n]
    rw [← assoc, ← comp_f, heM, S.t_kar]
  have e : S.t a ≫ K.d a b - M.d a b ≫ S.t b =
      -(q.f a ≫ S.s a ≫ M.d a b ≫ S.t b) := by
    have h1 : S.t a ≫ K.d a b = S.t a ≫ i.f a ≫ M.d a b ≫ S.t b := by
      rw [i.comm_assoc, S.it, ← eK.comm, ← assoc, htK]
    have h2 : S.t a ≫ i.f a = eM.f a - q.f a ≫ S.s a := by
      rw [← S.total a]; abel
    rw [h1, ← assoc (S.t a), h2, sub_comp, eM.comm_assoc, htM]
    simp
  rw [e]
  exact (LTheory.FactorsThrough.of_mem (hQ a) (q.f a) (S.s a ≫ M.d a b ≫ S.t b)).neg

private def KarSplit.quotInv (S : LTheory.KarSplit eK eM eQ i q) (heK : eK ≫ eK = eK) (heM : eM ≫ eM = eM)
    (hQ : ∀ n, F.U (Q.X n)) : F.proj.mapC M ⟶ F.proj.mapC K where
  f n := F.proj.F.map (S.t n)
  comm' a b _ := by
    simp only [LTheory.InvFunctor.mapC, Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp]
    exact (F.proj_map_eq_iff _ _).mpr (S.factorsThrough_comm F heK heM hQ a b)

@[simp] lemma KarSplit.quotInv_f : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) {K M Q : ChainComplex A.carrier ℤ} {eK : K ⟶ K} {eM : M ⟶ M} {eQ : Q ⟶ Q} {i : K ⟶ M} {q : M ⟶ Q} (S : HSFormal.LTheory.KarSplit eK eM eQ i q) (heK : CategoryTheory.CategoryStruct.comp eK eK = eK) (heM : CategoryTheory.CategoryStruct.comp eM eM = eM) (hQ : ∀ (n : ℤ), F.U (Q.X n)) (n : ℤ), (HSFormal.LTheory.KarSplit.quotInv F S heK heM hQ).f n = F.proj.F.map (S.t n) := by intros; rfl
theorem KarSplit.isKarEquiv_proj (S : LTheory.KarSplit eK eM eQ i q) (heK : eK ≫ eK = eK)
    (heM : eM ≫ eM = eM) (hQ : ∀ n, F.U (Q.X n)) :
    LTheory.IsKarEquiv (F.proj.mapH eK) (F.proj.mapH eM) (F.proj.mapH i) := by
  refine ⟨S.quotInv F heK heM hQ, ?_, ⟨Homotopy.ofEq ?_⟩, ⟨Homotopy.ofEq ?_⟩⟩
  · ext n
    change F.proj.F.map (eM.f n) ≫ F.proj.F.map (S.t n) ≫ F.proj.F.map (eK.f n) = F.proj.F.map (S.t n)
    rw [← Functor.map_comp, ← Functor.map_comp, S.t_kar]
  · ext n
    change F.proj.F.map (S.t n) ≫ F.proj.F.map (i.f n) = F.proj.F.map (eM.f n)
    rw [← Functor.map_comp]
    refine (F.proj_map_eq_iff _ _).mpr ?_
    have e : S.t n ≫ i.f n - eM.f n = -(q.f n ≫ S.s n) := by rw [← S.total n]; abel
    rw [e]
    exact (LTheory.FactorsThrough.of_mem (hQ n) (q.f n) (S.s n)).neg
  · ext n
    change F.proj.F.map (i.f n) ≫ F.proj.F.map (S.t n) = F.proj.F.map (eK.f n)
    rw [← Functor.map_comp, S.it]

end KarSplitQuot

namespace PairData

variable {A : LTheory.InvCat} {N : ℤ}

protected abbrev ofClosedZero (Q : LTheory.SymPoincare A.inv (N + 1)) : LTheory.PairData (LTheory.zeroP (J := A.inv) (N := N)) where
  D := Q.C
  pD := Q.p
  pD_idem := Q.p_idem
  support := Q.support
  j := 0
  j_kar := by simp
  δφ := LTheory.homotopyCongr (ofClosed Q).δφ (by simp) rfl
  δφ_kar := (ofClosed Q).δφ_kar
  symm := (ofClosed Q).symm

@[simp] lemma ofClosedZero_D (Q : LTheory.SymPoincare A.inv (N + 1)) : (PairData.ofClosedZero Q).D = Q.C := rfl

@[simp] lemma ofClosedZero_pD (Q : LTheory.SymPoincare A.inv (N + 1)) : (PairData.ofClosedZero Q).pD = Q.p := rfl

@[simp] lemma ofClosedZero_j (Q : LTheory.SymPoincare A.inv (N + 1)) : (PairData.ofClosedZero Q).j = 0 := rfl

@[simp]
lemma relTop_ofClosedZero (Q : LTheory.SymPoincare A.inv (N + 1)) (r : ℤ) :
    LTheory.relTop (PairData.ofClosedZero Q).δφ r = Q.φ.f r :=
  relTop_ofClosed Q r

lemma relDuality_ofClosedZero (Q : LTheory.SymPoincare A.inv (N + 1)) :
    LTheory.relDuality (PairData.ofClosedZero Q).δφ =
      Compression.dualHom A.inv (N + 1) (inr (0 : (LTheory.zeroP (J := A.inv) (N := N)).C ⟶ Q.C)) ≫ Q.φ := by
  ext r
  simp [relDuality_f]; erw [relTop_ofClosed]

theorem isPoincare_ofClosedZero (Q : LTheory.SymPoincare A.inv (N + 1)) : (PairData.ofClosedZero Q).IsPoincare := by
  rw [PairData.IsPoincare, relDuality_ofClosedZero]
  have hc : (PairData.ofClosedZero Q).coneIdem =
      LTheory.coneMap (j := (0 : (LTheory.zeroP (J := A.inv) (N := N)).C ⟶ Q.C))
        (j' := (0 : (LTheory.zeroP (J := A.inv) (N := N)).C ⟶ Q.C)) 0 Q.p (by simp) := rfl
  rw [hc]
  have h₁ := (isKarEquiv_inr_zero (B := (LTheory.zeroP (J := A.inv) (N := N)).C) Q.p_idem).dualHom
    (J := A.inv) (N := N + 1)
  refine (h₁.comp Q.poincare (dualHom_idem (coneMap_idem _ (by simp) Q.p_idem))
    (dualHom_idem Q.p_idem) Q.p_idem).of_eq ?_
  rw [dualHom_comp, assoc, Q.dualHom_p_comp_φ]

end PairData

namespace SymPoincare

variable {A : LTheory.InvCat} {N : ℤ}

private abbrev closedPair (Q : LTheory.SymPoincare A.inv (N + 1)) : LTheory.SymPair A.inv N :=
  ((LTheory.PairData.ofClosedZero Q).toPairOn (LTheory.PairData.isPoincare_ofClosedZero Q)).toPair

lemma closedPair_bd (Q : LTheory.SymPoincare A.inv (N + 1)) :
    Q.closedPair.bd = LTheory.zeroP (J := A.inv) (N := N) := rfl

lemma closedPair_mem {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (Q : LTheory.SymPoincare A.inv (N + 1))
    (r : ℤ) : F.U (Q.closedPair.bd.C.X r) :=
  F.U.prop_of_isZero (isZero_zeroP_X r)

lemma closedPair_toQuot (F : LTheory.KaroubiFiltration A) (Q : LTheory.SymPoincare A.inv (N + 1)) :
    Q.closedPair.toQuot F (closedPair_mem F Q) = Q.map F.proj := by
  refine LTheory.SymPoincare.ext_of_φ rfl HEq.rfl (heq_of_eq ?_)
  ext r
  rw [LTheory.SymPair.toClosed_φ_f]
  simp only [LTheory.SymPoincare.map_φ, LTheory.InvFunctor.mapDual_f]
  exact congrArg _ (LTheory.PairData.relTop_ofClosed Q r)

lemma cls_closedPair_bdLift (F : LTheory.KaroubiFiltration A) (Q : LTheory.SymPoincare A.inv (N + 1)) :
    LTheory.Lconc.cls (Q.closedPair.bdLift F (closedPair_mem F Q)) = 0 :=
  LTheory.Lconc.cls_eq_zero_of_p_eq_zero (by ext r; rfl)

end SymPoincare

section UnionQuot

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

lemma factorsThrough_hom_of_target {X Y : ChainComplex A ℤ} {a b : X ⟶ Y} (H : Homotopy a b)
    (hY : ∀ k, F.U (Y.X k)) (i k : ℤ) : LTheory.FactorsThrough F.U (H.hom i k) := by
  simpa using LTheory.FactorsThrough.of_mem (hY k) (H.hom i k) (𝟙 _)

lemma factorsThrough_conjHomotopy_hom {C C' : ChainComplex A ℤ} {f f' : C ⟶ C'}
    (Hf : Homotopy f f') (ψ : Compression.dualComplex A.inv N C ⟶ C) (hC : ∀ r, F.U (C.X r)) (i k : ℤ) :
    LTheory.FactorsThrough F.U ((LTheory.conjHomotopy Hf (Homotopy.refl ψ)).hom i k) := by
  simp only [LTheory.conjHomotopy, Homotopy.comp, Homotopy.trans_hom, Homotopy.compRight_hom,
    Homotopy.compLeft_hom, Homotopy.refl]
  refine ((factorsThrough_hom_of_target F _ (fun k ↦ hC (N - k)) i k).comp_right _).add
    (LTheory.FactorsThrough.comp_left _ (((factorsThrough_hom_of_target F _ hC i k).comp_right _).add ?_))
  simpa using LTheory.FactorsThrough.of_mem (hC i) (ψ.f i) (Hf.hom i k)

lemma factorsThrough_transposeHomFamily {C D : ChainComplex A ℤ}
    {h : ∀ i j, (Compression.dualComplex A.inv N C).X i ⟶ D.X j} (hh : ∀ i j, LTheory.FactorsThrough F.U (h i j))
    (i k : ℤ) : LTheory.FactorsThrough F.U (LTheory.transposeHomFamily A.inv N h i k) := by
  rw [LTheory.transposeHomFamily, Units.smul_def]
  exact (((hh _ _).star A.inv).comp_right _).smul (R := ℤ) _

lemma isKarEquiv_idem_comp {X Y : ChainComplex A ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} {f : X ⟶ Y}
    (h : LTheory.IsKarEquiv e e' f) (he : e ≫ e = e) : LTheory.IsKarEquiv e e' (e ≫ f) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  have hge : g ≫ e = g := by rw [← hg]; simp [he]
  exact ⟨g, hg, ⟨LTheory.homotopyCongr H₁ (by rw [← assoc, hge]) rfl⟩,
    ⟨LTheory.homotopyCongr (H₂.compLeft e) (by simp) (by simp [he])⟩⟩

theorem SymPair.isometric_toQuot_union (W : LTheory.SymPair A.inv N) (hU : ∀ r, F.U (W.bd.C.X r))
    (Z : LTheory.PairOn W.bd.neg) (hZ : ∀ r, F.U (Z.D.X r)) :
    LTheory.SymPoincare.Isometric (W.toQuot F hU) ((W.toPairOn.union Z).map F.proj) := by
  set σ := LTheory.BdSplit.ofRight W.bd (LTheory.zeroP (J := A.inv) (N := N)) rfl
  set W' := W.toPairOn
  set ι : W.D ⟶ (W'.union Z).C := Glue.ιW σ W' Z
  have hι : ι ≫ (W'.union Z).p = W.pD ≫ ι := Glue.ιW_pU σ W' Z
  refine W.isometric_toQuot F hU _ (W.pD ≫ ι) ?_ ?_ ?_
  · rw [assoc, hι, W.pD_idem_assoc, W.pD_idem_assoc]
  · have h := (Glue.splitBot σ W' Z).isKarEquiv_proj F W.pD_idem (Glue.pU_idem σ W' Z)
      fun n ↦ cone_X_mem F.U Z.j (hU (n - 1)) (hZ n)
    refine (isKarEquiv_idem_comp h ?_).of_eq ?_
    · rw [← Functor.map_comp]; exact congrArg _ W.pD_idem
    · rw [← Functor.map_comp]; rfl
  · intro r
    have key1 : (Glue.δφZ σ W' Z).hom (r - 1) r = (Glue.HW σ W' Z).hom (r - 1) r +
        ((1 / 2 : ℚ) • ((Glue.G σ W' Z).hom (r - 1) r +
          (LTheory.transposeHomotopy A.inv N (Glue.G σ W' Z)).hom (r - 1) r) +
          (Glue.HY σ W' Z).hom (r - 1) r) := by
      rw [Glue.δφZ, symmHomotopy_hom, ← transposeHomotopy_hom]
      simp only [Pi.smul_apply, Pi.add_apply, Glue.transposeHomotopy_Hns_hom, Glue.Hns_hom]
      module
    have key2 : (Compression.dualHom A.inv (N + 1) (W.pD ≫ ι)).f r ≫ W.top r ≫ (W.pD ≫ ι).f r =
        ((Glue.U σ W' Z).XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫
          (Glue.HW σ W' Z).hom (r - 1) r := by
      have h1 : A.inv.star (W.pD.f (N + 1 - r)) ≫ W.top r = W.top r :=
        star_comp_relTop W.δφ W.dualHom_pD_comp_δφ_hom r
      have h2 : W.top r ≫ W.pD.f r = W.top r := by
        simp only [LTheory.SymPair.top, LTheory.relTop, assoc, W.δφ_hom_comp_pD]
      simp only [Glue.HW, Homotopy.compRight_hom, Homotopy.compLeft_hom, dualHom_f, comp_f,
        A.inv.star_comp, assoc]
      rw [← star_f_XIsoOfEq_assoc, reassoc_of% h1, reassoc_of% h2]
      simp only [LTheory.SymPair.top, LTheory.relTop, assoc]
      rfl
    have hR : LTheory.FactorsThrough F.U ((1 / 2 : ℚ) • ((Glue.G σ W' Z).hom (r - 1) r +
          (LTheory.transposeHomotopy A.inv N (Glue.G σ W' Z)).hom (r - 1) r) +
          (Glue.HY σ W' Z).hom (r - 1) r) := by
      have hG (i k : ℤ) : LTheory.FactorsThrough F.U ((Glue.G σ W' Z).hom i k) :=
        factorsThrough_conjHomotopy_hom F _ _ hU i k
      refine (((hG _ _).add ?_).smul _).add ?_
      · rw [transposeHomotopy_hom]
        exact factorsThrough_transposeHomFamily F hG _ _
      · simp only [Glue.HY, Homotopy.compRight_hom, Homotopy.compLeft_hom]
        rw [← assoc]
        exact LTheory.FactorsThrough.of_mem (hZ r) _ _
    have hφ : (W'.union Z).φ.f r = LTheory.relTop (Glue.δφZ σ W' Z) r := rfl
    rw [hφ, key2, LTheory.relTop, key1, comp_add]; erw [sub_add_cancel_left]
    exact (hR.comp_left _).neg

end UnionQuot

lemma Lconc.eq_zero_of_neg {A : LTheory.InvCat} {N : ℤ} (hN : N < 0) (x : LTheory.Lconc A N) : x = 0 := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective x
  exact LTheory.Lconc.cls_eq_zero_of_neg hN P

namespace KaroubiFiltration

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} {j : ℕ}

lemma mapIter_incl_eq (j : ℕ) :
    CZ.mapIter j F.incl = (F.czIterSubIso j).inv ≫ (F.czIter j).incl := by
  rw [← F.czIterSubIso_hom_comp_mapIter_incl, Iso.inv_hom_id_assoc]

lemma mapIter_proj_eq (j : ℕ) :
    CZ.mapIter j F.proj ≫ (F.czIterQuotIso j).inv = (F.czIter j).proj := by
  rw [← F.proj_comp_czIterQuotIso_hom, assoc, Iso.hom_inv_id, comp_id]

lemma LiftingPairAt.map_incl_bdClsAt {D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)}
    (P : F.LiftingPairAt j D) : LTheory.Lconc.map (CZ.mapIter j F.incl) P.bdClsAt = 0 := by
  rw [KaroubiFiltration.LiftingPairAt.bdClsAt, ← AddMonoidHom.comp_apply, ← LTheory.Lconc.map_comp,
    F.czIterSubIso_hom_comp_mapIter_incl, LTheory.Lconc.map_cls]
  exact LTheory.Lconc.cls_eq_zero ⟨P.X, rfl⟩

lemma LiftingPairAt.map_incl_sgnBdClsAt {D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)}
    (P : F.LiftingPairAt j D) : LTheory.Lconc.map (CZ.mapIter j F.incl) P.sgnBdClsAt = 0 := by
  rw [KaroubiFiltration.LiftingPairAt.sgnBdClsAt, Units.smul_def, map_zsmul, P.map_incl_bdClsAt, smul_zero]

variable (F) in

private def closedLiftingPairAt (j : ℕ) (Q : LTheory.SymPoincare (A.czIter j).inv (N + 1)) :
    F.LiftingPairAt j (Q.map (CZ.mapIter j F.proj)) where
  X := Q.closedPair
  mem := LTheory.SymPoincare.closedPair_mem (F.czIter j) Q
  iso := .ofEq' (by
    rw [LTheory.SymPoincare.closedPair_toQuot]
    change _ = Q.map (CZ.mapIter j F.proj ≫ (F.czIterQuotIso j).inv)
    rw [mapIter_proj_eq])

@[simp]
lemma closedLiftingPairAt_bdClsAt (j : ℕ) (Q : LTheory.SymPoincare (A.czIter j).inv (N + 1)) :
    (F.closedLiftingPairAt j Q).bdClsAt = 0 := by
  rw [KaroubiFiltration.LiftingPairAt.bdClsAt]
  change LTheory.Lconc.map _ (LTheory.Lconc.cls (Q.closedPair.bdLift (F.czIter j) _)) = 0
  rw [LTheory.SymPoincare.cls_closedPair_bdLift, map_zero]

@[simp]
lemma closedLiftingPairAt_sgnBdClsAt (j : ℕ) (Q : LTheory.SymPoincare (A.czIter j).inv (N + 1)) :
    (F.closedLiftingPairAt j Q).sgnBdClsAt = 0 := by
  rw [KaroubiFiltration.LiftingPairAt.sgnBdClsAt, closedLiftingPairAt_bdClsAt, smul_zero]

end KaroubiFiltration

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

protected def LiftingClosedSub : Prop :=
  ∀ (k : ℕ) {N : ℤ} (D : LTheory.SymPoincare (F.quot.czIter k).inv N), 0 ≤ N → LTheory.NullCobordant D →
    ∀ W : LTheory.SymPoincare (A.czIter (k + 1)).inv (N + 1),
      LTheory.SymPoincare.Isometric (W.map (CZ.mapIter (k + 1) F.proj))
        ((CZ.lineData (F.quot.czIter k)).sym D) →
      ∀ (n : ℤ) (h : N + 1 = n + ((k + 1 : ℕ) : ℤ)),
        LTheory.Lmodel.ofDeg A n (k + 1) h (LTheory.Lconc.cls W) ∈ Set.range (LTheory.Lmodel.map F.incl n)

end KaroubiFiltration

protected def LiftingClosedSubAll : Prop :=
  ∀ (A : LTheory.InvCat) (F : LTheory.KaroubiFiltration A), F.LiftingClosedSub

namespace Lmodel

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} (hF : F.LiftingPairNull)
include hF

theorem bdry_ofDeg_liftingPairAt {n : ℤ} {j : ℕ} {N : ℤ} (hNj : N = n + j)
    (D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)) (P : F.LiftingPairAt j D) :
    bdry F hF n (Lmodel.ofDeg F.quot (n + 1) j (by rw [hNj]; ring) (LTheory.Lconc.cls D)) =
      Lmodel.ofDeg F.sub n j hNj P.sgnBdClsAt := by
  by_cases hN : 0 ≤ N + 1
  · rw [bdry_ofDeg_cls hF hNj D hN P.lineNeg, LTheory.KaroubiFiltration.LiftingPairAt.lineNeg_sgnBdClsAt,
      ofDeg_tensorLine]
  · rw [LTheory.Lconc.cls_eq_zero_of_neg (by omega) D, map_zero, map_zero,
      LTheory.Lconc.eq_zero_of_neg (by omega) P.sgnBdClsAt, map_zero]

omit hF

variable (F) in

theorem map_proj_map_incl (n : ℤ) (y : LTheory.Lmodel F.sub n) : Lmodel.map F.proj n (Lmodel.map F.incl n y) = 0 := by
  obtain ⟨k, x, rfl⟩ := exists_of y
  have h0 : (LTheory.Lconc.map ((F.czIter k).incl ≫ (F.czIter k).proj) :
      LTheory.Lconc (F.czIter k).sub (Lmodel.deg n k) →+ _) = 0 :=
    LTheory.Lconc.map_eq_zero_of_isZero fun X ↦ (F.czIter k).isZero_proj_obj X.2
  have key : LTheory.Lconc.map (CZ.mapIter k F.proj) (LTheory.Lconc.map (CZ.mapIter k F.incl) x) = 0 := by
    rw [← AddMonoidHom.comp_apply, ← LTheory.Lconc.map_comp, F.mapIter_incl_eq,
      ← F.proj_comp_czIterQuotIso_hom,
      show ((F.czIterSubIso k).inv ≫ (F.czIter k).incl) ≫ (F.czIter k).proj ≫
        (F.czIterQuotIso k).hom = (F.czIterSubIso k).inv ≫
          ((F.czIter k).incl ≫ (F.czIter k).proj) ≫ (F.czIterQuotIso k).hom by simp only [assoc],
      LTheory.Lconc.map_comp, LTheory.Lconc.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h0,
      AddMonoidHom.zero_apply, map_zero]
  rw [map_of, map_of, key, map_zero]

include hF in

theorem bdry_map_proj (n : ℤ) (y : LTheory.Lmodel A (n + 1)) : bdry F hF n (Lmodel.map F.proj (n + 1) y) = 0 := by
  obtain ⟨k, x, rfl⟩ := exists_ofDeg y
  have e : n + 1 + (k : ℤ) = n + k + 1 := by ring
  obtain ⟨Q, hQ⟩ := LTheory.Lconc.cls_surjective (LTheory.Lconc.castDeg e x)
  have hx : Lmodel.ofDeg A (n + 1) k rfl x = Lmodel.ofDeg A (n + 1) k (by ring) (LTheory.Lconc.cls Q) := by
    rw [hQ, ofDeg_castDeg]
  rw [hx, map_ofDeg, LTheory.Lconc.map_cls,
    bdry_ofDeg_liftingPairAt hF rfl _ (F.closedLiftingPairAt k Q),
    LTheory.KaroubiFiltration.closedLiftingPairAt_sgnBdClsAt, map_zero]

include hF in

theorem map_incl_bdry (n : ℤ) (y : LTheory.Lmodel F.quot (n + 1)) :
    Lmodel.map F.incl n (bdry F hF n y) = 0 := by
  obtain ⟨k, x, rfl⟩ := exists_ofDeg y
  have e : n + 1 + (k : ℤ) = n + k + 1 := by ring
  obtain ⟨D, hD⟩ := LTheory.Lconc.cls_surjective (LTheory.Lconc.castDeg e x)
  have hx : Lmodel.ofDeg F.quot (n + 1) k rfl x = Lmodel.ofDeg F.quot (n + 1) k (by ring) (LTheory.Lconc.cls D) := by
    rw [hD, ofDeg_castDeg]
  rw [hx]
  by_cases hN : 0 ≤ n + k + 1
  · obtain ⟨P⟩ := F.nonempty_liftingPairAt_succ k D hN
    rw [bdry_ofDeg_cls hF rfl D hN P, map_ofDeg, P.map_incl_sgnBdClsAt, map_zero]
  · rw [LTheory.Lconc.cls_eq_zero_of_neg (by omega) D, map_zero, map_zero, map_zero]

include hF in

theorem exact_U (n : ℤ) : Function.Exact (bdry F hF n) (Lmodel.map F.incl n) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨k, x, rfl⟩ := exists_of y
    rw [map_of, of_eq_zero_iff] at hy
    obtain ⟨l, hkl, hl⟩ := hy
    rw [← map_mapIter_transit] at hl
    rw [← of_transit hkl x]
    obtain ⟨Q, hQ⟩ := LTheory.Lconc.cls_surjective (Lmodel.transit F.sub n hkl x)
    rw [← hQ] at hl ⊢
    rw [LTheory.Lconc.map_cls, LTheory.Lconc.cls_eq_zero_iff] at hl
    let Q' : LTheory.SymPoincare (F.czIter l).sub.inv (Lmodel.deg n l) := Q.map (F.czIterSubIso l).inv
    have hQ' : Q'.map (F.czIter l).incl = Q.map (CZ.mapIter l F.incl) := by
      change Q.map ((F.czIterSubIso l).inv ≫ (F.czIter l).incl) = _
      rw [F.mapIter_incl_eq]
    rw [← hQ'] at hl
    obtain ⟨T⟩ := nullCobordant_iff_nonempty_pairOn.1 hl
    let X : LTheory.SymPair (A.czIter l).inv (Lmodel.deg n l) := T.toPair
    have mem : ∀ r, (F.czIter l).U (X.bd.C.X r) := fun r ↦ (Q'.C.X r).2
    let D := (X.toQuot (F.czIter l) mem).map (F.czIterQuotIso l).hom
    let P : F.LiftingPairAt l D :=
      (X.liftingPair (F.czIter l) mem).ofIsometry (.ofEq' (LTheory.SymPoincare.map_hom_inv _ _).symm)
    have hP : P.bdClsAt = LTheory.Lconc.cls Q := by
      change LTheory.Lconc.map (F.czIterSubIso l).hom (LTheory.Lconc.cls Q') = _
      rw [LTheory.Lconc.map_cls, LTheory.SymPoincare.map_inv_hom]
    have hb := bdry_ofDeg_liftingPairAt hF (deg_eq n l) D P
    rw [LTheory.KaroubiFiltration.LiftingPairAt.sgnBdClsAt, hP, Units.smul_def, map_zsmul,
      ← Units.smul_def] at hb
    refine ⟨((l : ℤ).negOnePow) • Lmodel.ofDeg F.quot (n + 1) l (by rw [deg_eq]; ring) (LTheory.Lconc.cls D),
      ?_⟩
    rw [Units.smul_def, map_zsmul, ← Units.smul_def, hb, smul_smul, Int.units_mul_self, one_smul,
      of_eq_ofDeg]
  · rintro ⟨z, rfl⟩
    exact map_incl_bdry hF n z

variable (F) in

private abbrev repQ (n : ℤ) (j : ℕ) (D : LTheory.SymPoincare (F.quot.czIter j).inv (Lmodel.deg n j + 1)) :
    LTheory.Lmodel F.quot (n + 1) :=
  Lmodel.of F.quot (n + 1) j (LTheory.Lconc.castDeg (deg_add n 1 j).symm (LTheory.Lconc.cls D))

lemma repQ_sym (n : ℤ) (j : ℕ) (D : LTheory.SymPoincare (F.quot.czIter j).inv (Lmodel.deg n j + 1)) :
    repQ F n (j + 1) ((CZ.lineData (F.quot.czIter j)).sym D) = repQ F n j D := by
  rw [repQ, repQ, ← LTheory.Lconc.tensorLine_cls, ← of_tensorLine j, LTheory.Lconc.tensorLine_castDeg]

lemma exists_liftingPairAt_transit {n : ℤ} {k : ℕ}
    (D : LTheory.SymPoincare (F.quot.czIter k).inv (Lmodel.deg n k + 1)) (P₀ : F.LiftingPairAt k D) :
    ∀ j (hj : k ≤ j), ∃ (D' : LTheory.SymPoincare (F.quot.czIter j).inv (Lmodel.deg n j + 1))
      (P' : F.LiftingPairAt j D') (u : ℤˣ),
      repQ F n j D' = repQ F n k D ∧ P'.bdClsAt = u • Lmodel.transit F.sub n hj P₀.bdClsAt := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨D, P₀, 1, rfl, by rw [transit_self, one_smul]; rfl⟩
  | succ j hkj ih =>
    obtain ⟨D', P', u, hrep, hP'⟩ := ih
    refine ⟨(CZ.lineData (F.quot.czIter j)).sym D', P'.lineNeg, -u, ?_, ?_⟩
    · rw [repQ_sym, hrep]
    · rw [LTheory.KaroubiFiltration.LiftingPairAt.lineNeg_bdClsAt, hP', transit_succ hkj, Units.smul_def,
        Units.smul_def, map_zsmul, Units.val_neg, neg_smul]

lemma exists_cls_eq_map_proj {j : ℕ} {N : ℤ} {D : LTheory.SymPoincare (F.quot.czIter j).inv (N + 1)}
    (P : F.LiftingPairAt j D) (h : P.bdClsAt = 0) :
    ∃ E : LTheory.SymPoincare (A.czIter j).inv (N + 1),
      LTheory.Lconc.cls D = LTheory.Lconc.cls (E.map (CZ.mapIter j F.proj)) := by
  have h1 : LTheory.Lconc.cls (P.bd.map (F.czIterSubIso j).hom) = 0 := by
    rw [← LTheory.Lconc.map_cls]; exact h
  have h2 : LTheory.NullCobordant P.bd := by
    have := (LTheory.Lconc.cls_eq_zero_iff.1 h1).map (F.czIterSubIso j).inv
    rwa [LTheory.SymPoincare.map_hom_inv] at this
  obtain ⟨T₀⟩ := nullCobordant_iff_nonempty_pairOn.1 h2
  let Z : LTheory.PairOn P.X.bd.neg := ((LTheory.PairData.ofPairOn T₀).map (F.czIter j).incl).neg.toPairOn
    (LTheory.PairData.neg_isPoincare (LTheory.PairData.map_isPoincare _ (LTheory.PairData.isPoincare_ofPairOn T₀)))
  have hZ : ∀ r, (F.czIter j).U (Z.D.X r) := fun r ↦ (T₀.D.X r).2
  refine ⟨P.X.toPairOn.union Z, ?_⟩
  obtain ⟨e⟩ := LTheory.SymPair.isometric_toQuot_union (F.czIter j) P.X P.mem Z hZ
  have h3 := LTheory.Lconc.cls_eq_of_isometry ((e.symm.trans P.iso).map (F.czIterQuotIso j).hom)
  rw [LTheory.SymPoincare.map_inv_hom] at h3
  rw [← h3]
  congr 1
  change (P.X.toPairOn.union Z).map ((F.czIter j).proj ≫ (F.czIterQuotIso j).hom) = _
  rw [F.proj_comp_czIterQuotIso_hom]

include hF in

theorem exact_Q (n : ℤ) : Function.Exact (Lmodel.map F.proj (n + 1)) (bdry F hF n) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨k, x, rfl⟩ := exists_of y
    obtain ⟨D, hD⟩ := LTheory.Lconc.cls_surjective (LTheory.Lconc.castDeg (deg_add n 1 k) x)
    have hx : Lmodel.of F.quot (n + 1) k x = repQ F n k D := by
      rw [repQ, hD, LTheory.Lconc.castDeg_castDeg]; rfl
    rw [hx] at hy ⊢
    by_cases hN : 0 ≤ Lmodel.deg n k + 1
    · obtain ⟨P₀⟩ := F.nonempty_liftingPairAt_succ k D hN
      have hy' : Lmodel.of F.sub n (k + 1) P₀.bdClsAt = 0 := by
        rw [repQ, bdry_of, LTheory.Lconc.castDeg_castDeg, LTheory.Lconc.castDeg_self,
          LTheory.KaroubiFiltration.bdLevel_cls, F.bdVal_eq hF hN P₀,
          LTheory.KaroubiFiltration.LiftingPairAt.sgnBdClsAt, Units.smul_def, map_zsmul] at hy
        rcases Int.units_eq_one_or ((k + 1 : ℕ) : ℤ).negOnePow with h | h <;>
          rw [h] at hy <;> simpa using hy
      obtain ⟨l, hl, hl0⟩ := (of_eq_zero_iff _).1 hy'
      obtain ⟨D', P', u, hrep, hP'⟩ := exists_liftingPairAt_transit (F := F) (n := n) (k := k + 1)
        ((CZ.lineData (F.quot.czIter k)).sym D) P₀ l hl
      have hP0 : P'.bdClsAt = 0 :=
        hP'.trans ((congrArg (fun z ↦ u • z) hl0).trans (smul_zero u))
      obtain ⟨E, hE⟩ := exists_cls_eq_map_proj P' hP0
      refine ⟨Lmodel.of A (n + 1) l (LTheory.Lconc.castDeg (deg_add n 1 l).symm (LTheory.Lconc.cls E)), ?_⟩
      rw [← repQ_sym, ← hrep, repQ, map_of, LTheory.Lconc.map_castDeg, LTheory.Lconc.map_cls, hE]
    · refine ⟨0, ?_⟩
      rw [map_zero, repQ, LTheory.Lconc.cls_eq_zero_of_neg (by omega) D, map_zero, map_zero]
  · rintro ⟨z, rfl⟩
    exact bdry_map_proj hF n z

theorem exact_A (hA : F.LiftingClosedSub) (n : ℤ) :
    Function.Exact (Lmodel.map F.incl n) (Lmodel.map F.proj n) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨k, x, rfl⟩ := exists_of y
    rw [map_of, of_eq_zero_iff] at hy
    obtain ⟨l, hkl, hl⟩ := hy
    rw [← map_mapIter_transit] at hl
    rw [← of_transit hkl x]
    obtain ⟨P, hP⟩ := LTheory.Lconc.cls_surjective (Lmodel.transit A n hkl x)
    rw [← hP] at hl ⊢
    rw [LTheory.Lconc.map_cls, LTheory.Lconc.cls_eq_zero_iff] at hl
    by_cases hN : 0 ≤ Lmodel.deg n l
    · have hW := (CZ.lineHom (CZ.mapIter l F.proj)).symMapIsometry P
      have h := hA l (P.map (CZ.mapIter l F.proj)) hN hl ((CZ.lineData (A.czIter l)).sym P)
        ⟨hW.symm⟩ n (by rw [deg_eq]; push_cast; ring)
      rwa [← LTheory.Lconc.tensorLine_cls, ofDeg_tensorLine l (deg_eq n l), ← of_eq_ofDeg] at h
    · rw [LTheory.Lconc.cls_eq_zero_of_neg (by omega) P, map_zero]
      exact ⟨0, map_zero _⟩
  · rintro ⟨z, rfl⟩
    exact map_proj_map_incl F n z

end Lmodel

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

private def LiftingClosedSub' : Prop :=
  ∀ (k : ℕ) {N : ℤ} (P : LTheory.SymPoincare (A.czIter k).inv N), 0 ≤ N →
    LTheory.NullCobordant (P.map (CZ.mapIter k F.proj)) →
    ∀ (n : ℤ) (h : N = n + (k : ℤ)),
      LTheory.Lmodel.ofDeg A n k h (LTheory.Lconc.cls P) ∈ Set.range (LTheory.Lmodel.map F.incl n)

theorem liftingClosedSub_iff : F.LiftingClosedSub ↔ F.LiftingClosedSub' := by
  constructor
  · intro hA k N P hN hP n h
    have hW := (CZ.lineHom (CZ.mapIter k F.proj)).symMapIsometry P
    have h' := hA k (P.map (CZ.mapIter k F.proj)) hN hP ((CZ.lineData (A.czIter k)).sym P)
      ⟨hW.symm⟩ n (by rw [h]; push_cast; ring)
    rwa [← LTheory.Lconc.tensorLine_cls, LTheory.Lmodel.ofDeg_tensorLine k h] at h'
  · intro hA k N D hN hD W ⟨e⟩ n h
    exact hA (k + 1) W (by omega)
      ((LTheory.LineData.NullCobordant.sym (CZ.lineData (F.quot.czIter k)) hD).of_isometry e.symm) n h

end KaroubiFiltration

namespace Lmodel

variable {A : LTheory.InvCat}

theorem exactAll_A (hA : LTheory.LiftingClosedSubAll) (F : LTheory.KaroubiFiltration A) (n : ℤ) :
    Function.Exact (Lmodel.map F.incl n) (Lmodel.map F.proj n) :=
  exact_A (hA A F) n

theorem exactAll_Q (hL : LTheory.LiftingPairNullAll) (F : LTheory.KaroubiFiltration A) (n : ℤ) :
    Function.Exact (Lmodel.map F.proj (n + 1)) (bdryAll hL F n) :=
  exact_Q (hL A F) n

theorem exactAll_U (hL : LTheory.LiftingPairNullAll) (F : LTheory.KaroubiFiltration A) (n : ℤ) :
    Function.Exact (bdryAll hL F n) (Lmodel.map F.incl n) :=
  exact_U (hL A F) n

end Lmodel

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Instance
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory

noncomputable section

protected def DecBijModel : Prop :=
  ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ) (n : ℤ),
    0 ≤ n → Function.Bijective (LTheory.Lmodel.cls (LTheory.finSuppFreeQG G T) n)

protected def lowerLModel (hL : LTheory.LiftingPairNullAll) (hA : LTheory.LiftingClosedSubAll) (hD : LTheory.DecBijModel) :
    LTheory.LowerLTheory where
  L := LTheory.Lmodel
  grp := fun A n ↦ inferInstanceAs (AddCommGroup (LTheory.Lmodel A n))
  map Φ n := LTheory.Lmodel.map Φ n
  map_id A n := LTheory.Lmodel.map_id A n
  map_comp Φ Ψ n := LTheory.Lmodel.map_comp Φ Ψ n
  map_unitaryIso e n := LTheory.Lmodel.map_unitaryIso e n
  map_finSum h n := LTheory.Lmodel.map_finSum h n
  cls A N := LTheory.Lmodel.cls A N
  cls_map Φ N x := LTheory.Lmodel.cls_map Φ N x
  bdry F n := LTheory.Lmodel.bdryAll hL F n
  exact_A F n := LTheory.Lmodel.exactAll_A hA F n
  exact_Q F n := LTheory.Lmodel.exactAll_Q hL F n
  exact_U F n := LTheory.Lmodel.exactAll_U hL F n
  bdry_natural Φ n := LTheory.Lmodel.bdryAll_natural hL Φ n
  bsign := LTheory.Lmodel.bsign
  bdry_pair F := LTheory.Lmodel.bdryAll_pair hL F
  dec_bij G _ _ T n hn := hD G T n hn

section Sanity

variable (hL : LTheory.LiftingPairNullAll) (hA : LTheory.LiftingClosedSubAll) (hD : LTheory.DecBijModel)

@[simp]
lemma lowerLModel_L : (LTheory.lowerLModel hL hA hD).L = LTheory.Lmodel := rfl

@[simp]
lemma lowerLModel_map {A B : LTheory.InvCat} (Φ : A ⟶ B) (n : ℤ) :
    (LTheory.lowerLModel hL hA hD).map Φ n = LTheory.Lmodel.map Φ n := rfl

@[simp]
lemma lowerLModel_cls (A : LTheory.InvCat) (N : ℤ) :
    (LTheory.lowerLModel hL hA hD).cls A N = LTheory.Lmodel.cls A N := rfl

@[simp]
lemma lowerLModel_bdry {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (n : ℤ) :
    (LTheory.lowerLModel hL hA hD).bdry F n = LTheory.Lmodel.bdry F (hL A F) n := rfl

@[simp]
lemma lowerLModel_bsign (N : ℤ) : (LTheory.lowerLModel hL hA hD).bsign N = 1 := rfl

end Sanity

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LiftingPairNullAll ∧ OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LiftingClosedSubAll

def H2 : Prop := (∀ (A : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvCat) (N : ℤ), OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.HalfLineSplitKar A N) → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.NegKAll → (∀ (A : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvCat) (N : ℤ), OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.UnionRel A N) → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.DecBijModel

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := fun h1 h2 hHL hK hU ↦ ⟨OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.lowerLModel h1.1 h1.2 (h2 hHL hK hU)⟩

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
