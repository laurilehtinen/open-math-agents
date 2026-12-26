import OMAReductions.R_RiemannZetaValues_irrational_odd_R3

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Transcendence/MixedTate, license Apache-2.0) with a brief bridge to FormalConjectures.Wikipedia.RiemannZetaValues.
This closed atomic reduction tree partitions the 649-module (~6.9 MB stripped)
proof of `RiemannZetaValues.irrational_odd` into 19 reductions and 20 leaf proofs,
each <= 460 KB and <= 290 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`GenericPoint`, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {ι κ : Type*}
section
variable {α β γ : Type*} {x : ι → α}
lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _
lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn
lemma finiteRange_comp (hx : (Set.range x).Finite) (f : κ → ι) :
    (Set.range (fun i ↦ x (f i))).Finite :=
  hx.subset (Set.range_comp_subset_range _ _)
lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _
lemma finiteRange_sumElim {y : κ → α} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    (Set.range (Sum.elim x y)).Finite := by
  rw [Set.Sum.elim_range]
  exact hx.union hy
lemma finiteRange_map₂ {y : ι → β} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite)
    (f : α → β → γ) :
    (Set.range (fun i ↦ f (x i) (y i))).Finite := by
  refine (hx.image2 f hy).subset ?_
  rintro _ ⟨i, rfl⟩
  exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)
end
open IntermediateField
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}
public def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)
lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl
lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩
lemma jointField_le {F : IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i, x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff
lemma jointField_mono (h : Set.range x ⊆ Set.range y) :
    jointField x ≤ jointField y :=
  adjoin.mono ℚ _ _ h
public def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩
@[simp] lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl
lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h
lemma jointField_sumElim (x : ι → K) (y : κ → K) :
    jointField (Sum.elim x y) = jointField x ⊔ jointField y := by
  rw [jointField, Set.Sum.elim_range, adjoin_union]
  rfl
lemma jointDegree_sumElim_le (x : ι → K) (y : κ → K) :
    jointDegree (Sum.elim x y) ≤ jointDegree x * jointDegree y := by
  rw [jointDegree_eq, jointField_sumElim]
  exact finrank_sup_le _ _
lemma jointField_const [Nonempty ι] (x : K) :
    jointField (fun _ : ι ↦ x) = ℚ⟮x⟯ := by
  rw [jointField, Set.range_const]
lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x : K} (hx : IsAlgebraic ℚ x) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree := by
  rw [jointDegree_eq, jointField_const, adjoin.finrank hx.isIntegral]
lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm
lemma jointDegree_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : ι → K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x := by
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq, jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm
lemma jointDegree_pos_iff : 0 < jointDegree x ↔ NumberField (jointField x) := by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)
lemma jointDegree_one_iff : jointDegree x = 1 ↔ ∀ i, x i ∈ (⊥ : IntermediateField ℚ K) :=
  finrank_adjoin_eq_one_iff.trans Set.range_subset_iff
@[simp] lemma jointDegree_rat (x : ι → ℚ) : jointDegree x = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ ℚ).algebraMap_mem (x i)
@[simp] lemma jointDegree_ratCast (x : ι → ℚ) : jointDegree (fun i ↦ (x i : K)) = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ K).algebraMap_mem (x i)
@[simp] lemma jointDegree_zero : jointDegree (0 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ zero_mem _
@[simp] lemma jointDegree_one : jointDegree (1 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ one_mem _
lemma jointDegree_pos_iff_of_finite (hx : (Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i, IsAlgebraic ℚ (x i) := by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_, fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have := hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (h i).isIntegral
lemma jointDegree_le_of_mem (F : IntermediateField ℚ K) [NumberField F]
    (h : ∀ i, x i ∈ F) :
    jointDegree x ≤ Module.finrank ℚ F :=
  finrank_le_of_le_right (jointField_le.mpr h)
lemma jointDegree_le [NumberField K] (x : ι → K) :
    jointDegree x ≤ Module.finrank ℚ K := by
  rw [jointDegree_eq, ← finrank_top' (E := K)]
  exact finrank_le_of_le_right le_top
lemma jointDegree_mono_of_pos (hy : 0 < jointDegree y) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  have := jointDegree_pos_iff.mp hy
  jointDegree_le_of_mem (jointField y) h
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)
lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)
lemma jointDegree_mono (hy : (Set.range y).Finite) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono_of_pos (jointDegree_pos hy) h
lemma jointDegree_le_of_subset (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono hy (jointField_le.mp (jointField_mono h))
lemma jointDegree_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    jointDegree (fun i ↦ x (f i)) ≤ jointDegree x :=
  jointDegree_mono hx fun i ↦ mem_jointField x (f i)
lemma minpoly_degree_le_jointDegree (hx : (Set.range x).Finite) (i : ι) :
    (minpoly ℚ (x i)).natDegree ≤ jointDegree x := by
  rw [← jointDegree_const (ι := Unit)]
  exact jointDegree_comp_le hx (fun _ ↦ i)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
variable {K L : Type*} [Field K] [Field L]
section
variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma base_surjective : Function.Surjective (base (K := L)) :=
  fun p ↦ ⟨⟨p, Classical.ofNonempty⟩, rfl⟩
public instance : Nonempty (Emb L) := base_surjective.nonempty
lemma comap_surjective (i : K →+* L) : Function.Surjective (comap i) := by
  rintro ⟨p, σ⟩
  obtain ⟨τ, ht⟩ := exists_comp_eq i σ
  exact ⟨⟨p, τ⟩, congrArg (mk p) ht⟩
end
section
variable {ι : Type*} {f g : Emb K → ℝ}
lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩
lemma light.of_nonneg_of_le (hg : light g) (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) :
    light f :=
  hg.mono fun v ↦ ((abs_of_nonneg (hf v)).trans_le (h v)).trans (le_abs_self _)
lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩
lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero
lemma light.add (hf : light f) (hg : light g) : light (fun v ↦ f v + g v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨_, hF.add hG, fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩
lemma light.neg (hf : light f) : light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le
lemma light.abs (hf : light f) : light (fun v ↦ |f v|) :=
  hf.mono fun _ ↦ (abs_abs _).le
lemma light.sub (hf : light f) (hg : light g) : light (fun v ↦ f v - g v) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v
lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))
lemma light_squeeze {h : Emb K → ℝ} (hf : light f) (hg : light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  exact le_trans (abs_le'.mpr ⟨(hr v).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))),
    (neg_le_neg (hl v)).trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩)
    (le_abs_self _)
lemma light.max (hf : light f) (hg : light g) : light (fun v ↦ max (f v) (g v)) :=
  light_squeeze hf (hf.abs.add hg.abs) (fun _ ↦ le_max_left ..)
    (fun _ ↦ max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
lemma light.indicator (hf : light f) (s : Set (Emb K)) : light (s.indicator f) := by
  exact hf.mono (fun v ↦ norm_indicator_le_norm_self (s := s) f v)
lemma light.comap (hf : light f) (i : K →+* L) : light (fun w ↦ f (w.comap i)) := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨F, hF, fun w ↦ hb (w.comap i)⟩
lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ if_neg hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]
lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ if_neg h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp
lemma light.bounded (hf : light f) : ∃ C, ∀ v, |f v| ≤ C := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨_, fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}
section
variable {f g : (K →+* closureAt p) → ℝ}
lemma localMean_mono (hf : ∃ a, ∀ σ, a ≤ f σ) (hg : ∃ b, ∀ σ, g σ ≤ b)
    (h : ∀ σ, f σ ≤ g σ) :
    localMean K p f ≤ localMean K p g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  rw [← sub_nonneg, ← map_sub]
  exact (localMean_mem_Icc (b := b - a) (fun σ ↦
    ⟨sub_nonneg.mpr (h σ), sub_le_sub (hb σ) (ha σ)⟩)).1
lemma localMean_abs_le {b : ℝ} (h : ∀ σ, |f σ| ≤ b) : |localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))
@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1
end
variable {f g : Emb K → ℝ}
lemma light.hasSum (hf : light f) : HasSum (fun p ↦ contribution p f) (mean K f) := by
  obtain ⟨F, hF, hb⟩ := hf
  have hs : Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p, σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum
lemma contribution_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ contribution p f := by
  obtain ⟨c, hc⟩ := hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b := c) (fun σ ↦
    ⟨h ⟨p, σ⟩, (le_abs_self _).trans (hc ⟨p, σ⟩)⟩)).1
lemma mean_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)
lemma mean_mono (hf : light f) (hg : light g) (h : ∀ v, f v ≤ g v) :
    mean K f ≤ mean K g := by
  rw [← sub_nonneg, ← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))
lemma contribution_le_mean (p : Option Nat.Primes) (hf : light f) (h : ∀ v, 0 ≤ f v) :
    contribution p f ≤ mean K f :=
  le_hasSum hf.hasSum _ (fun _ _ ↦ contribution_nonneg hf h)
lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]
@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ if_neg h)]
  exact localMean_const c
lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g
lemma mean_neg (f : Emb K → ℝ) : mean K (fun v ↦ -f v) = -mean K f := map_neg _ f
lemma mean_sub (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v - g v) = mean K f - mean K g := map_sub _ f g
lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f
lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]
end
section
open scoped BigOperators
variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma localMean_eq_expect (p : Option Nat.Primes) (f : (K →+* closureAt p) → ℝ) :
    localMean K p f = 𝔼 σ, f σ := localMean_comp (RingHom.id K) f
lemma contribution_comap (i : K →+* L) (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p (fun w ↦ f (w.comap i)) = contribution p f := by
  rw [contribution_apply _ f, localMean_eq_expect]
  exact localMean_comp i (fun σ ↦ f ⟨p, σ⟩)
lemma mean_comap (i : K →+* L) {f : Emb K → ℝ} (hf : light f) :
    mean L (fun w ↦ f (w.comap i)) = mean K f := by
  apply mean_eq_of_hasSum
  simp only [contribution_comap]
  exact hf.hasSum
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] (p : Option Nat.Primes)
public def completedEquiv : (K →+* closureAt p) ≃ (K →+* completedAt p) :=
  (RingHom.equivRatAlgHom K (closureAt p)).trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ (fun _ ↦ IsAlgClosed.splits _)).trans
      (RingHom.equivRatAlgHom K (completedAt p)).symm)
public abbrev ofCompleted (κ : K →+* completedAt p) : Emb K :=
  ⟨p, (completedEquiv p).symm κ⟩
lemma completedEquiv_eq (σ : K →+* closureAt p) :
    completedEquiv p σ = (mk p σ).cHom := by
  ext x
  rfl
lemma cHom_ofCompleted (κ : K →+* completedAt p) : (ofCompleted p κ).cHom = κ := by
  unfold ofCompleted
  rw [← completedEquiv_eq, Equiv.apply_symm_apply]
lemma ofCompleted_cHom (v : Emb K) : ofCompleted v.base v.cHom = v := by
  obtain ⟨p, σ⟩ := v
  unfold ofCompleted
  rw [← completedEquiv_eq]
  change mk p ((completedEquiv p).symm _) = _
  rw [Equiv.symm_apply_apply]
end
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
public def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
public abbrev place : Place K := .fin v
public def e : ℕ := v.asIdeal.ramificationIdx ℤ
public def f : ℕ := v.asIdeal.inertiaDeg ℤ
public def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
public def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
public def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
public abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
public def place (v : PPlace K p) : Place K := .fin v.val
public def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
public def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf : Prop := v.base = none
public def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
public def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
public structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
public def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
public def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
public instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
public instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
public instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
public instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v : PPlace K p)
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Value ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
public def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
public def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]
@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]
lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]
lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]
lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]
lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]
lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
end FinPlace
lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v : FinPlace K)
lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw
lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime
@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩
lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]
public instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v : Place K)
@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)
lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)
lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)
lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩
lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]
lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]
lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
public instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩
public instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
public instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Padic ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
public def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose
@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]
variable {p}
lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp
@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm
public abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
public instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm
lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
public instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
public instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
public instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _
lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional
lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
public def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
public def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
public def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]
lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Product ===
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall; rintro (_ | _)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Logs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)
section
variable {x y : K} {a b : ℝ}
lemma abv_mul_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp b) :
    v.abv (x * y) ≤ exp (a + b) := by
  rw [map_mul, exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le
lemma abv_pow_le (hx : v.abv x ≤ exp a) (n : ℕ) :
    v.abv (x ^ n) ≤ exp (n * a) := by
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) hx _
lemma abv_prod_le {s : Finset ι} {f : ι → K} {g : ι → ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp (g i)) :
    v.abv (∏ i ∈ s, f i) ≤ exp (∑ i ∈ s, g i) := by
  rw [map_prod, exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ v.abv.nonneg _) h
lemma abv_prod_le_const {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∏ i ∈ s, f i) ≤ exp (s.card * a) := by
  simpa using v.abv_prod_le (g := fun _ ↦ a) h
lemma abv_div_le (hx : v.abv x ≤ exp a) (y : K) :
    v.abv (x / y) ≤ exp (a - log (v.abv y)) := by
  rw [map_div₀, div_eq_mul_inv, sub_eq_add_neg, ← log_inv, exp_add]
  exact mul_le_mul hx (le_exp_log _) (inv_nonneg.mpr (v.abv.nonneg _)) (exp_pos _).le
lemma abv_add_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x + y) ≤ exp (v.arch (log 2) + a) := by
  unfold arch
  split
  · rw [exp_add, exp_log (by norm_num), two_mul]
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rename_i hv
    rw [zero_add]
    exact (v.isNonarchimedean hv x y).trans (max_le hx hy)
lemma abv_sub_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x - y) ≤ exp (v.arch (log 2) + a) := by
  rw [sub_eq_add_neg]
  exact v.abv_add_le hx (by rwa [v.abv.map_neg])
lemma abv_sum_le_of_card {s : Finset ι} {f : ι → K} (hb : s.card ≤ exp b)
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch b + a) := by
  unfold arch
  split
  · rw [exp_add]
    refine (v.abv.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (exp_pos _).le
  · rename_i hv
    rw [zero_add]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty, map_zero]
      exact (exp_pos _).le
    · exact ((v.isNonarchimedean hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma abv_sum_le {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch (log s.card) + a) :=
  v.abv_sum_le_of_card (le_exp_log _) h
lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv
lemma abv_intCast_le {z : ℤ} (hz : |(z : ℝ)| ≤ exp a) : v.abv z ≤ exp (v.arch a) := by
  unfold arch
  split <;> rename_i hv
  · rwa [v.abv_intCast_of_base hv]
  · rw [exp_zero]
    exact (v.isNonarchimedean hv).apply_intCast_le_one
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
private lemma log_pair (a : K) :
    light (fun v ↦ log (v.abv a)) ∧ mean K (fun v ↦ log (v.abv a)) = 0 := by
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  have h : (fun v : Emb K ↦ log (v.abv a)) =
      (fun v ↦ log ((v.comap i).place.abv y)) := by
    funext v
    rw [place_abv]; rfl
  rw [h]
  have hf := Place.hasFiniteSupport_log y
  exact ⟨light_comp_place i _ hf, (mean_comp_place i _ hf).trans (Place.product_formula y)⟩
lemma light_log (x : K) : light (fun v ↦ log (v.abv x)) :=
  (log_pair x).1
lemma product_formula (x : K) : mean K (fun v ↦ log (v.abv x)) = 0 :=
  (log_pair x).2
lemma isIntegral_iff (a : K) :
    IsIntegral ℤ a ↔ ∀ v : Emb K, v.base ≠ none → v.abv a ≤ 1 := by
  refine ⟨fun ha v hv ↦ abv_le_one_of_isIntegral (v.isNonarchimedean hv) ha, fun h ↦ ?_⟩
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  suffices hy : IsIntegral ℤ y from hy.map i.toIntAlgHom
  refine (FinPlace.isIntegral_iff y).mpr fun w ↦ ?_
  obtain ⟨v, hv⟩ := place_surjective (Place.fin w)
  obtain ⟨v, rfl⟩ := comap_surjective i v
  rw [← Place.abv_fin, ← hv, place_abv]
  apply h v
  rw [← base_comap i, ← base_place, hv]
  exact Option.some_ne_none _
end
public def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))
public def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)
lemma logs_comap (w : Emb L) (f : K →+* L) (x : ι → K) :
    (w.comap f).logs x = w.logs (fun i ↦ f (x i)) := rfl
lemma logsAff_comap (w : Emb L) (f : K →+* L) (x : ι → K) :
    (w.comap f).logsAff x = w.logsAff (fun i ↦ f (x i)) := by
  rw [logsAff, logs_comap]
  refine congrArg w.logs (funext ?_)
  rintro (_ | i)
  · exact map_one _
  · rfl
variable {x : ι → K}
lemma abv_le_exp_logs (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logs x) :=
  (le_ciSup (finiteRange_map hx v.abv).bddAbove i).trans (le_exp_log _)
lemma logs_le (hne : x ≠ 0) {a : ℝ} (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logs x ≤ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i⟩
  have hbd : BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
    ⟨_, Set.forall_mem_range.mpr h⟩
  exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)
@[simp] lemma logs_zero : v.logs (0 : ι → K) = 0 := by
  cases isEmpty_or_nonempty ι <;> simp [logs]
lemma abv_le_exp_logsAff (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logsAff x) :=
  v.abv_le_exp_logs (finiteRange_option hx 1) (some i)
lemma logsAff_nonneg (hx : (Set.range x).Finite) : 0 ≤ v.logsAff x :=
  by simpa [logsAff] using v.abv_le_exp_logs (finiteRange_option hx 1) none
lemma logsAff_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logsAff x ≤ a := by
  refine v.logs_le (Function.ne_iff.mpr ⟨none, one_ne_zero⟩) ?_
  rintro (_ | i)
  · exact (map_one _).trans_le (one_le_exp_iff.mpr ha)
  · exact h i
@[simp] lemma logsAff_zero : v.logsAff (0 : ι → K) = 0 :=
  le_antisymm (v.logsAff_le le_rfl (by simp)) (v.logsAff_nonneg Set.finite_range_const)
lemma logs_const [Nonempty ι] (a : K) :
    v.logs (fun _ : ι ↦ a) = log (v.abv a) := by simp [logs]
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Budget ===
section
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
variable (v : Place K)
public def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)
lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)
@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]
variable {x : ι → K}
lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i
lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr
lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)
lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩
lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))
lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))
lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)
lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]
lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i
lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])
lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm
lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]
lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring
end Place
lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)
namespace FinPlace
variable (w : FinPlace K)
lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩
lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'
lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)
end FinPlace
namespace Place
lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))
variable (v : Place K) {x : ι → K}
lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)
lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)
lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _
lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)
omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none
lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))
lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)
end Place
variable {x : ι → K}
namespace Emb
variable {E : Type*} [Field E]
lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
end Emb
lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
variable {ι K L : Type*} [Field K] [Field L]
section
variable [CharZero K] {x : ι → K}
lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dif_pos (And.intro hx h)]
  rfl
lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dif_neg hx]
variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)
lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl
lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)
end
section
variable [NumberField K] {x : ι → K}
lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm
lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)
lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))
end
variable [CharZero K]
namespace Emb
variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}
lemma light_logs (hx : (Set.range x).Finite) : light (fun v ↦ v.logs x) := by
  have := numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma light_logsAff (hx : (Set.range x).Finite) : light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)
lemma mean_logs (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma mean_logsAff (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)
lemma projectiveHeight_le (hx : (Set.range x).Finite) (hne : x ≠ 0)
    {f : Emb K → ℝ} (hf : light f)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f := by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)
lemma affineHeight_le (hx : (Set.range x).Finite)
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ mean K f := by
  rw [← mean_logsAff hx]
  exact mean_mono (light_logsAff hx) hf fun v ↦ v.logsAff_le (hn v) (h v)
lemma height_le {a : K}
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ v : Emb K, v.abv a ≤ exp (f v)) :
    height a ≤ mean K f :=
  affineHeight_le Set.finite_range_const hf hn (fun v _ ↦ h v)
private lemma nonneg (hx : (Set.range x).Finite) : 0 ≤ projectiveHeight x := by
  rw [← mean_logs hx]
  by_cases h : x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)
end Emb
lemma projectiveHeight_nonneg (x : ι → K) : 0 ≤ projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  · have := jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge
lemma affineHeight_nonneg (x : ι → K) : 0 ≤ affineHeight x := projectiveHeight_nonneg _
lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _
lemma Emb.affineHeight_le' [Algebra.IsAlgebraic ℚ K] {x : ι → K}
    {f : Emb K → ℝ} (hf : Emb.light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ Emb.mean K f := by
  by_cases hx : (Set.range x).Finite
  · exact Emb.affineHeight_le hx hf hn h
  · rw [affineHeight, projectiveHeight_junk]
    · exact Emb.mean_nonneg hf hn
    · rw [Option.range_elim]
      exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))
variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}
private lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')
lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h
lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()
lemma norm_map_le (f : K →+* ℂ) (a : K) :
    ‖f a‖ ≤ exp ((minpoly ℚ a).natDegree * height a) :=
  Emb.abv_le ⟨none, f⟩ a
lemma exists_nat_denom (hx : (Set.range x).Finite) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (jointDegree x * affineHeight x) ∧
      ∀ i, IsIntegral ℤ ((d : K) * x i) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  obtain ⟨d, hd, hd', hd''⟩ := Place.exists_denominator (jointRep x) (finiteRange_jointRep hx)
  refine ⟨d, hd, hd', fun i ↦ ?_⟩
  have h := (hd'' i).map (algebraMap (jointField x) K).toIntAlgHom
  rw [map_mul, map_natCast] at h
  exact h
lemma exists_nat_denom_single (a : K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp ((minpoly ℚ a).natDegree * height a) ∧
      IsIntegral ℤ ((d : K) * a) := by
  obtain ⟨d, hd, hd', hd''⟩ := exists_nat_denom (Set.finite_range (fun _ : Unit ↦ a))
  rw [jointDegree_const] at hd'
  exact ⟨d, hd, hd', hd'' ()⟩
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)
@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)
@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero
section Reindex
variable {x : ι → K} {y : κ → K}
lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j
lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]
lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h
lemma affineHeight_congr (h : Set.range x = Set.range y) :
    affineHeight x = affineHeight y := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Option.range_elim, h]
lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)
lemma affineHeight_comp_surjective (x : ι → K) {f : κ → ι} (hf : Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x := by
  apply affineHeight_congr
  rw [← Function.comp_def, Set.range_comp, hf.range_eq, Set.image_univ]
lemma affineHeight_const [Nonempty ι] (a : K) :
    affineHeight (fun _ : ι ↦ a) = height a := by
  unfold height
  exact affineHeight_congr (by simp)
lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())
lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)
lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _
lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]
lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a
@[simp] lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)
@[simp] lemma affineHeight_one : affineHeight (1 : ι → K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)
end Reindex
section Scaling
variable {x : ι → K}
lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb
lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹
lemma affineHeight_ratios (hx : (Set.range x).Finite) {i : ι} (h : x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x := by
  rw [affineHeight_of_one ⟨i, div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)
end Scaling
section Powers
@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]
lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]
lemma height_eq_zero_of_pow_eq_one {a : K} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    height a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)
end Powers
namespace Emb
public structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a
namespace Budget
variable {f g : Emb K → ℝ} {a b : ℝ}
lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩
lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩
lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩
lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩
lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost
end Budget
lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩
lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩
end Emb
section Arithmetic
variable {x y : ι → K}
lemma affineHeight_sumElim_le {y : κ → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y := by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))
lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)
lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))
lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))
lemma affineHeight_sub_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y) := by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)
lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const
lemma height_div_le (a b : K) : height (a / b) ≤ height a + height b := by
  rw [div_eq_mul_inv, ← height_inv b]
  exact height_mul_le a _
lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const
@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const
lemma height_sub_le (a b : K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const
lemma affineHeight_pow_le (hx : (Set.range x).Finite) (n : ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _
lemma affineHeight_prod_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s, x j i) ≤ ∑ j ∈ s, affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i
lemma affineHeight_sum_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s, x j i) ≤ log s.card + ∑ j ∈ s, affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f := fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))
lemma height_prod_le (s : Finset ι) (x : ι → K) :
    height (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)
lemma height_sum_le (s : Finset ι) (x : ι → K) :
    height (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)
lemma affineHeight_sum_le_joint {x : ι → κ → K}
    (hx : (Set.range (Function.uncurry x)).Finite) (s : Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s, x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i, j))
lemma height_sum_le_joint (hx : (Set.range x).Finite) (s : Finset ι) :
    height (∑ i ∈ s, x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)
lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))
lemma affineHeight_sigma_le [Fintype κ] {J : κ → Type*} {x : (Σ j, J j) → K}
    (hx : (Set.range x).Finite) :
    affineHeight x ≤ ∑ j, affineHeight (fun i ↦ x ⟨j, i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_, Finset.mem_univ _, i.2, rfl⟩)
lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)
end Arithmetic
section
variable (v : Emb K)
lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)
lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩
lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)
lemma le_norm_map (f : K →+* ℂ) {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none, f⟩ ha
lemma abs_log_norm_map_le (f : K →+* ℂ) (a : K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none, f⟩ a
end
lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, if_pos rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, if_neg ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne
lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Machine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open PolyAction
public structure Layout extends Config where
  B : Type
  J : Type
  [finB : Fintype B]
  [finJ : Fintype J]
  [decB : DecidableEq B]
  [decJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  valid : toConfig.Valid B
  cardJ : (Fintype.card J : ℝ) ≤ exp ℓ
namespace Layout
public instance _mtInst_118 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.finB
public instance _mtInst_119 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype.{0} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.finJ
public instance _mtInst_120 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → DecidableEq.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.decB
public instance _mtInst_121 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → DecidableEq.{1} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.decJ
public instance _mtInst_122 : ∀ (self : OAI.NumberTheory.Transcendence.Mobile.Layout), Nonempty.{1} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.nonemptyJ
variable (e : Layout)
public instance : Nonempty e.B := Fintype.card_pos_iff.mp e.valid.b_pos
public instance : NeZero e.n := by
  have hn : 0 < (e.n : ℝ) := (Real.exp_pos _).trans_le e.valid.n_ge
  exact ⟨by exact_mod_cast hn.ne'⟩
public instance : Coe Layout Config := ⟨Layout.toConfig⟩
public abbrev Z := ZMod e.n
public abbrev SampleIdx := Sample e.B e
public abbrev Memory := e.B ⊕ e.B
public abbrev JointIdx := e.B ⊕ e.Memory
public abbrev deg := e.D e.B
public abbrev MonIdx := Mon e.JointIdx e.deg
public def carryRadius : ℤ := ⌈exp (5 * e.s : ℝ)⌉
public abbrev Carry := ↥(Finset.Icc (-e.carryRadius) e.carryRadius)
public abbrev Clock := Matrix e.B e.B e.Z
public structure Slot where
  tag : e.SampleIdx
  u : e.B → e.Z
  S : e.Clock
  guess : Bool → e.B → e.Carry
deriving DecidableEq
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {x y : e.Slot}, Eq.{1} x.tag y.tag → Eq.{1} x.u y.u → Eq.{1} x.S y.S → Eq.{1} x.guess y.guess → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2 _h3 _h4; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext_iff : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {x y : e.Slot}, Eq.{1} x y ↔ Eq.{1} x.tag y.tag ∧ Eq.{1} x.u y.u ∧ Eq.{1} x.S y.S ∧ Eq.{1} x.guess y.guess := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1, _h2, _h3⟩; exact _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext _h0 _h1 _h2 _h3⟩
public abbrev Guess := Bool → e.B → e.Carry
public def slotEquiv :
    e.Slot ≃ e.SampleIdx × (e.B → e.Z) × e.Clock × e.Guess where
  toFun s := (s.tag, s.u, s.S, s.guess)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
public instance : Fintype e.Slot := Fintype.ofEquiv _ e.slotEquiv.symm
public abbrev Sector := e.Slot × e.J
public abbrev Full := e.Sector × e.MonIdx
public structure Control (R : Type) where
  speed : Bool → e.B → e.Memory → R
  pen : Matrix e.B e.B R
public structure Machine (R : Type) where
  tagLabel : e.SampleIdx → e.B → e.Z
  handle : Bool → e.J → GL e.B e.Z
  r : e.B
  η : e.SampleIdx → e.B → R
  move : Bool → e.B → Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
  ctl : e.Control R
public inductive Inst
  | step (src : Bool) (a : e.B)
  | scan (phase : Bool) (a : e.B)
  | pulse (reverse : Bool)
  | write
variable {e} {R : Type}
@[simp]
public def Inst.src : e.Inst → Bool
  | .step v _ => v
  | .scan .. => true
  | .pulse .. => false
  | .write => false
@[simp]
public def Inst.dst : e.Inst → Bool
  | .step v _ => !v
  | .scan .. => true
  | .pulse .. => false
  | .write => false
public def scanList (phase : Bool) (a : e.B) : List e.Inst :=
  [.step true a, .scan phase a, .step false a]
variable (e)
public def sweepList (phase : Bool) : List e.Inst :=
  (Finset.univ : Finset e.B).toList.flatMap (scanList phase)
public def recipe : List e.Inst :=
  [.write, .pulse true] ++ e.sweepList true ++
  [.pulse false] ++ e.sweepList false ++ [.write]
variable {e}
public def signed {X : Type*} [Neg X] (b : Bool) (x : X) : X :=
  if b then -x else x
namespace Machine
variable (m : e.Machine R)
public def position (v : Bool) (i : e.Sector) : e.B → e.Z :=
  (m.handle v i.2).val *ᵥ i.1.u
public def pulseFn (b : Bool) (i : e.Sector) : e.Sector :=
  let g := (m.handle false i.2)⁻¹.val
  let x := m.tagLabel i.1.tag
  ({ i.1 with
     u := i.1.u + signed b (g *ᵥ x)
     S := i.1.S + signed b g }, i.2)
public def pulsePerm (b : Bool) : Equiv.Perm e.Sector where
  toFun := m.pulseFn b
  invFun := m.pulseFn (!b)
  left_inv i := by cases b <;> simp [pulseFn, signed]
  right_inv i := by cases b <;> simp [pulseFn, signed]
end Machine
public def routed {S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0
public def copied {S I V U : Type} [DecidableEq S] [Zero R]
    (A : Matrix (I × V) (I × U) R) : Matrix ((S × I) × V) ((S × I) × U) R :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then A (i.1.2, i.2) (j.1.2, j.2) else 0
variable [CommRing R]
public def shiftMat (b : e.B → R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg 1 (Sum.elim b 0)
public def readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 0 M 1) (Sum.elim 0 b)
public def writeMat (P : Matrix e.B e.B R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 (Matrix.fromCols 0 P) 0 1) 0
namespace Machine
variable (m : e.Machine R)
public def scanM (b : Bool) (a : e.B) : Matrix e.Memory e.B R :=
  Matrix.of fun i j => if j = m.r then m.ctl.speed b a i * e.n else 0
public def scanCarry (b : Bool) (a : e.B) (s : e.Sector) : R :=
  (m.position true s m.r).val - (e.n : R) * (s.1.guess b a).val
public def scanMat (b : Bool) (a : e.B) (s : e.Sector) : Matrix e.MonIdx e.MonIdx R :=
  readMat (m.scanM b a) (m.scanCarry b a s • m.ctl.speed b a)
public def op : e.Inst → Matrix e.Full e.Full R
  | .step v a => copied (m.move v a)
  | .scan b a => routed 1 (m.scanMat b a)
  | .pulse b => routed (m.pulsePerm b) fun s => shiftMat (signed b (m.η s.1.tag))
  | .write => routed 1 fun _ => writeMat m.ctl.pen
public def run (li : List e.Inst) : Matrix e.Full e.Full R :=
  (li.map m.op).prod
public def full : Matrix e.Full e.Full R := m.run e.recipe
end Machine
variable (e)
public abbrev WorldData := World e.B e e.J
public abbrev SampleData := Samples e.B e
variable {e}
public def load (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* R)
    (u : w.Param → R) (v : z.Param → R) (ctl : e.Control R) : e.Machine R where
  tagLabel := z.label
  handle := w.handle
  r := w.r
  η := z.atPlace σ v
  move := w.atPlace σ u
  ctl := ctl
section
variable (w : e.WorldData) (z : e.SampleData)
public inductive Param where
  | move (a : w.Param)
  | sample (a : z.Param)
  | speed (b : Bool) (a : e.B) (i : e.Memory)
  | pen (i j : e.B)
public def family (σ : qbar →+* R) (t : Param w z → R) : e.Machine R :=
  load w z σ (fun a => t (.move a)) (fun a => t (.sample a))
    ⟨fun b a i => t (.speed b a i), Matrix.of fun i j => t (.pen i j)⟩
public def polyMachine : e.Machine (MvPolynomial (Param w z) qbar) :=
  family w z MvPolynomial.C MvPolynomial.X
end
@[simp] lemma signed_false {X : Type*} [Neg X] (x : X) : signed false x = x := rfl
@[simp] lemma signed_true {X : Type*} [Neg X] (x : X) : signed true x = -x := rfl
lemma signed_add {X : Type*} [AddCommGroup X] (b) (x y : X) :
    signed b (x + y) = signed b x + signed b y := by
  cases b <;> simp [add_comm]
lemma signed_mulVec {I J : Type*} [Fintype J] (b : Bool)
    (A : Matrix I J R) (x : J → R) :
    signed b (A *ᵥ x) = A *ᵥ signed b x := by
  cases b <;> simp [mulVec_neg]
namespace Machine
section
omit [CommRing R]
variable (m : e.Machine R) (b : Bool) (i : e.Sector)
@[simp] lemma pulsePerm_tag : (m.pulsePerm b i).1.tag = i.1.tag := rfl
@[simp] lemma pulsePerm_guess : (m.pulsePerm b i).1.guess = i.1.guess := rfl
@[simp] lemma pulsePerm_j : (m.pulsePerm b i).2 = i.2 := rfl
lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl
lemma pulsePerm_S : (m.pulsePerm b i).1.S =
    i.1.S + signed b (m.handle false i.2)⁻¹.val := rfl
@[simp] lemma position_pulsePerm :
    m.position false (m.pulsePerm b i) = m.position false i + signed b (m.tagLabel i.1.tag) := by
  simp [position, pulsePerm_u, mulVec_add, signed_mulVec, mulVec_mulVec]
lemma pulsePerm_symm : (m.pulsePerm b).symm = m.pulsePerm (!b) := by
  ext j : 1
  rfl
lemma pulsePerm_cancel : m.pulsePerm true (m.pulsePerm false i) = i :=
  (m.pulsePerm false).symm_apply_apply i
end
variable (m : e.Machine R)
@[simp] lemma run_nil : m.run [] = 1 := rfl
lemma run_cons (a : e.Inst) (l : List e.Inst) : m.run (a :: l) = m.op a * m.run l := rfl
lemma run_append (l l' : List e.Inst) : m.run (l ++ l') = m.run l * m.run l' := by
  simp [run]
end Machine
public inductive Walk : Bool → Bool → List e.Inst → Prop
  | nil (v : Bool) : Walk v v []
  | cons {v : Bool} {l : List e.Inst} (a : e.Inst) (h : Walk v a.src l) :
      Walk v a.dst (a :: l)
lemma Walk.append {v w z : Bool} {l l' : List e.Inst}
    (h : Walk w z l) (h' : Walk v w l') : Walk v z (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact Walk.cons a ih
lemma walk_scanList (b : Bool) (i : e.B) : Walk false false (scanList b i) :=
  Walk.cons (.step true i) (Walk.cons (.scan b i) (Walk.cons (.step false i) (Walk.nil false)))
lemma walk_sweepList (b : Bool) : Walk false false (e.sweepList b) := by
  suffices ∀ l : List e.B, Walk false false (l.flatMap (scanList b)) from this _
  intro l
  induction l with
  | nil => exact Walk.nil _
  | cons i _ ih => exact (walk_scanList b i).append ih
lemma walk_recipe : Walk false false e.recipe := by
  unfold recipe
  refine Walk.append ?_ (Walk.cons .write (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList false)
  refine Walk.append ?_ (Walk.cons (.pulse false) (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList true)
  exact Walk.cons .write (Walk.cons (.pulse true) (Walk.nil false))
lemma sweepList_length (b : Bool) :
    (e.sweepList b).length = Fintype.card e.B * 3 := by
  have h (l : List e.B) : (l.flatMap (scanList b)).length = l.length * 3 := by
    induction l with
    | nil => rfl
    | cons a _ ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp [scanList, Nat.add_mul, Nat.add_comm]
  simp only [sweepList, h, Finset.length_toList, Finset.card_univ]
lemma recipe_length : e.recipe.length = 6 * Fintype.card e.B + 4 := by
  simp only [recipe, List.length_append, List.length_cons, List.length_nil, sweepList_length]
  omega
end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Carry ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
section Saw
variable {n : ℕ}
public def saw (k : ℕ) (x : ZMod n) : ℤ := ((k*x).val : ℤ) / k
@[simp] lemma saw_one (x : ZMod n) : saw 1 x = x.val := by simp [saw]
variable [NeZero n]
lemma abs_saw_mul_lt {k : ℕ} (hk : 0 < k) (x : ZMod n) :
    |saw k x| * k < (n : ℤ) := by
  rw [saw, abs_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))]
  apply (Int.ediv_mul_le _ (by positivity)).trans_lt
  exact_mod_cast ZMod.val_lt _
private def potential (t : ℤ) (x : ZMod n) : ℤ :=
  if 0 ≤ t then x.val else - (x.val : ℤ)
private lemma potential_est {x y : ZMod n} {t : ℤ} (h : y = x + t) :
    let charge := |t| + potential t x - potential t y
    (charge = 0 ∧ (y.val : ℤ) = x.val + t) ∨ (n : ℤ) ≤ charge := by
  have hx := x.val_lt
  have hy := y.val_lt
  intro charge
  have hdiv : (n : ℤ) ∣ charge := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold charge potential
    split
    · rw [abs_of_nonneg ‹_›]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
    · rw [abs_of_neg (by omega)]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
  rcases lt_trichotomy charge 0 with hc | hc | hc
  · have hle := Int.le_of_dvd (neg_pos.mpr hc) (dvd_neg.mpr hdiv)
    have := abs_nonneg t
    unfold charge potential at hle; split at hle <;> omega
  · left; refine ⟨hc, ?_⟩
    unfold charge potential at hc; split at hc
    · rw [abs_of_nonneg ‹_›] at hc; omega
    · rw [abs_of_neg (by omega)] at hc; omega
  · exact .inr (Int.le_of_dvd hc hdiv)
variable {I : Type*} [Fintype I]
public def Mostly (δ : ℝ) (P : I → Prop) : Prop :=
  ∃ s : Finset I, (s.card : ℝ) ≤ δ * Fintype.card I ∧ ∀ i ∉ s, P i
lemma Mostly.imp {δ : ℝ} {P Q : I → Prop} (h : Mostly δ P) (hp : ∀ i, P i → Q i) :
    Mostly δ Q := by
  obtain ⟨s, hc, hm⟩ := h
  exact ⟨s, hc, fun i hi => hp i (hm i hi)⟩
lemma Mostly.mono {δ ε : ℝ} {P : I → Prop} (h : Mostly δ P) (hδε : δ ≤ ε) :
    Mostly ε P := by
  obtain ⟨s, hs, hm⟩ := h
  exact ⟨s, hs.trans (by gcongr), hm⟩
lemma mostly_all {δ : ℝ} (hδ : 0 ≤ δ) {P : I → Prop} (h : ∀ i, P i) : Mostly δ P :=
  ⟨∅, by simp; positivity, fun i _ => h i⟩
lemma mostly_forall {J : Type*} [Fintype J] {δ : ℝ} {P : J → I → Prop}
    (h : ∀ j, Mostly δ (P j)) : Mostly (Fintype.card J * δ) (fun i => ∀ j, P j i) := by
  classical
  choose s hs hm using h
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    apply le_trans (Finset.sum_le_sum (fun j _ => hs j))
    simp [mul_assoc]
  · exact fun i hi j => hm j i fun hj => hi (Finset.mem_biUnion.mpr ⟨j, by simp, hj⟩)
lemma mostly_val {δ : ℝ} (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly δ (fun i => ((x (p i)).val : ℤ) = (x i).val + t i) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let bad i := ((x (p i)).val : ℤ) ≠ (x i).val + t i
  refine ⟨Finset.univ.filter bad, ?_, by simp [bad]⟩
  let w i : ℝ := potential (t i) (x i)
  have bound (i) : (if bad i then (1:ℝ) else 0) * n ≤
      δ * n + w i - w (p i) := by
    have aux : (if bad i then (1:ℤ) else 0) * n ≤
        |t i| + potential (t i) (x i) - potential (t (p i)) (x (p i)) := by
      rw [ht]
      rcases potential_est (hx i) with ⟨he, hg⟩|hle
      · rw [he, if_neg (not_not.mpr hg), zero_mul]
      · apply le_trans _ hle; split <;> simp
    calc
      _ ≤ |(t i : ℝ)| + w i - w (p i) := by unfold w; exact_mod_cast aux
      _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ hn).mp (hb i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.sum_mul, Finset.sum_boole, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Equiv.sum_comp p w, add_sub_cancel_right,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h
  rw [mul_comm]
  exact le_of_mul_le_mul_right h hn
lemma mostly_saw {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly (k * δ) (fun i => saw k (x (p i)) = saw k (x i) + t i) := by
  refine Mostly.imp (mostly_val p (fun i => (k : ZMod n) * x i) (fun i => k * t i)
    (by simp [hx, mul_add]) (by simp [ht]) ?_) ?_
  · intro i
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _)
  · intro i hi
    unfold saw
    rw [hi, Int.add_mul_ediv_left _ _ (by positivity)]
end Saw
open Matrix
open Real (exp log)
open MatrixApprox
variable {B : Type} {r s : ℝ}
public def VecSmall {R : Type} [Norm R] (r : ℝ) (x : B → R) : Prop :=
  ∀ i, ‖x i‖ ≤ exp r
namespace VecSmall
lemma mono {R : Type} [Norm R] {x : B → R}
    (hx : VecSmall r x) (hrs : r ≤ s) : VecSmall s x :=
  fun i => (hx i).trans (Real.exp_le_exp.mpr hrs)
variable {K : Type} [NormedField K] {x y : B → K}
lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le
lemma add (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x + y) :=
  fun i => norm_add_le_exp (hx i) (hy i)
lemma neg (hx : VecSmall r x) : VecSmall r (-x) :=
  fun i => by simpa using hx i
lemma sub (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma smul (hx : VecSmall r x) {a : K} (ha : ‖a‖ ≤ exp s) : VecSmall (s+r) (a • x) :=
  fun i => norm_mul_le_exp ha (hx i)
lemma signed (hx : VecSmall r x) (b : Bool) : VecSmall r (Layout.signed b x) := by
  cases b
  · exact hx
  · exact hx.neg
lemma mulVec {I : Type} [Fintype B] (hx : VecSmall r x) {M : Matrix I B K} (hM : MatSmall s M) :
    VecSmall (s + r + log (Fintype.card B)) (M *ᵥ x) := by
  intro i
  exact norm_sum_le_exp (fun j => norm_mul_le_exp (hM i j) (hx j))
end VecSmall
lemma glCast_apply [Fintype B] [DecidableEq B] (R : Type) [CommRing R]
    (g : GL B ℤ) (i j) :
    (glCast R g).val i j = (g.val i j : R) := rfl
namespace GLBound
variable [Fintype B] [DecidableEq B]
section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}
lemma mat (h : GLBound r g) : MatSmall r g.val := h.1
lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩
lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩
end
variable {K : Type} [NormedField K]
lemma one : GLBound 0 (1 : GL B K) :=
  ⟨MatSmall.one, by rw [inv_one]; exact MatSmall.one⟩
lemma mul {g h : GL B K} (hg : GLBound r g) (hh : GLBound s h) :
    GLBound (r + s + log (Fintype.card B)) (g * h) := by
  refine ⟨hg.mat.mul hh.mat, ?_⟩
  rw [_root_.mul_inv_rev, add_comm r]
  exact hh.inv.mat.mul hg.inv.mat
lemma complex {g : GL B ℤ} (h : GLBound r g) : GLBound r (glCast ℂ g) := by
  constructor
  · intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.1 i j
  · rw [← _root_.map_inv]
    intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.2 i j
end GLBound
namespace Layout
lemma gsmul {R : Type} [CommRing R] [Fintype B] [DecidableEq B]
    (g : GL B R) (x : B → R) : g • x = g.val *ᵥ x := rfl
lemma smul_signed {G X : Type} [Group G] [AddGroup X] [DistribMulAction G X]
    (g : G) (b) (x : X) : g • signed b x = signed b (g • x) := by cases b <;> simp
end Layout
lemma VecSmall.gsmul {K : Type} [NormedField K] [Fintype B] [DecidableEq B] {x : B → K}
    (hx : VecSmall r x) {g : GL B K} (hg : GLBound s g) :
    VecSmall (s + r + log (Fintype.card B)) (g • x) :=
  hx.mulVec hg.mat
section Reduce
variable (n : ℕ) (x y : B → ℤ)
lemma reduce_add : reduce n (x+y) = reduce n x + reduce n y := by ext; simp [reduce]
lemma reduce_neg : reduce n (-x) = - reduce n x := by ext; simp [reduce]
lemma reduce_sub : reduce n (x-y) = reduce n x - reduce n y := by ext; simp [reduce]
lemma reduce_zero : reduce n (0 : B → ℤ) = 0 := by ext; simp [reduce]
lemma reduce_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    reduce n (g • x) = glCast (ZMod n) g • reduce n x := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom _) g.val x i
lemma frac_add : frac n (x+y) = frac n x + frac n y := by ext; simp [frac, add_div]
lemma frac_neg : frac n (-x) = - frac n x := by ext; simp [frac, neg_div]
lemma frac_sub : frac n (x-y) = frac n x - frac n y := by ext; simp [frac, sub_div]
lemma frac_zero : frac n (0 : B → ℤ) = 0 := by ext; simp [frac]
lemma frac_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    frac n (g • x) = glCast ℂ g • frac n x := by
  have e (t : B → ℤ) : frac n t = (n : ℂ)⁻¹ • (Int.castRingHom ℂ ∘ t) := by
    ext
    simp [frac, div_eq_inv_mul]
  rw [e, e, Layout.gsmul, Layout.gsmul, mulVec_smul]
  congr 1
  exact funext (RingHom.map_mulVec (Int.castRingHom ℂ) g.val x)
lemma norm_frac (i) : ‖frac n x i‖ = |(x i : ℝ)| / n := by simp [frac]
lemma cast_mul_frac [NeZero n] (i) : (n : ℂ) * frac n x i = x i := by
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)
open Layout
lemma reduce_signed (b) : reduce n (signed b x) = signed b (reduce n x) := by
  cases b <;> simp [reduce_neg]
lemma frac_signed (b) : frac n (signed b x) = signed b (frac n x) := by
  cases b <;> simp [frac_neg]
end Reduce
namespace Layout
variable {n : ℕ}
public def vals (x : B → ZMod n) : B → ℤ := fun i => (x i).val
public def excess (n : ℕ) (x : B → ℤ) (i : B) : ℤ :=
  (vals (reduce n x) i - x i) / n
variable [NeZero n]
@[simp] lemma reduce_vals (x : B → ZMod n) : reduce n (vals x) = x := by
  ext i; exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
lemma vals_bound (x : B → ZMod n) : VecSmall 0 (frac n (vals x)) := by
  intro i
  rw [Real.exp_zero, norm_frac, div_le_one (by exact_mod_cast NeZero.pos n)]
  unfold vals
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (x i).val_lt.le
lemma excess_eq (x : B → ℤ) (i) :
    n * excess n x i = vals (reduce n x) i - x i := by
  unfold excess
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact congrFun (reduce_vals (reduce n x)) i
lemma cast_excess (x : B → ℤ) (i) :
    (excess n x i : ℂ) = frac n (vals (reduce n x)) i - frac n x i := by
  apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 from by exact_mod_cast NeZero.ne n)
  rw [mul_sub, cast_mul_frac, cast_mul_frac]
  exact_mod_cast excess_eq x i
lemma excess_bound {x : B → ℤ} (hx : VecSmall r (frac n x)) :
    VecSmall (max 0 r + 1) (excess n x) := by
  intro i
  change |((excess n x i : ℤ) : ℝ)| ≤ _
  rw [← Complex.norm_intCast, cast_excess]
  exact (vals_bound _).sub hx i
variable {e : Layout}
lemma scan_read (m : e.Machine ℂ) (b a) {P : GL e.B ℂ}
    (h : ∀ y : e.B → ℂ, (P • y) m.r = y m.r) {t : e.Sector} {x : e.B → ℤ}
    (hx : reduce e.n x = m.position true t) (z : e.B → ℂ) :
    e.n * z m.r + m.scanCarry b a t =
      (e.n : ℂ) * (SumPoint P e.n z x m.r +
        (excess e.n x m.r - (t.1.guess b a).val)) := by
  have hz : (P⁻¹ • z) m.r = z m.r := by rw [← h (P⁻¹ • z), smul_inv_smul]
  rw [Machine.scanCarry, SumPoint, Pi.add_apply, ← gsmul, hz,
    cast_excess, hx]
  have he : (e.n : ℂ) * frac e.n (vals (m.position true t)) m.r =
      ((m.position true t m.r).val : ℂ) := by
    rw [cast_mul_frac, vals, Int.cast_natCast]
  rw [← he]
  ring
lemma sumPoint_def [Fintype B] [DecidableEq B] (P : GL B ℂ) (l : ℕ) (z x) :
    SumPoint P l z x = P⁻¹ • z + frac l x := rfl
lemma sumPoint_action (w : e.WorldData) (v) (T : GL e.B ℤ) (z x) :
    SumPoint (w.P (!v)) e.n (w.action v T • z) (T • x) =
      glCast ℂ T • SumPoint (w.P v) e.n z x := by
  simp [sumPoint_def, World.action, mul_smul, frac_gsmul, smul_add]
public abbrev Box (r : ℝ) := ↥(Finset.Icc (-⌈exp r⌉) ⌈exp r⌉)
public def box {x : ℤ} (h : ‖x‖ ≤ exp r) : Box r :=
  ⟨x, Finset.mem_Icc.mpr (abs_le.mp (by
    have h' : |(x:ℝ)| ≤ (⌈exp r⌉ : ℤ) := h.trans (Int.le_ceil _)
    exact_mod_cast h'))⟩
lemma card_box (hr : 0 ≤ r) : (Fintype.card (Box r) : ℝ) ≤ exp (r + 5) := by
  have h1 : 0 ≤ ⌈exp r⌉ := by positivity
  rw [Fintype.card_coe, ← Int.cast_natCast (R := ℝ),
    Int.card_Icc_of_le _ _ (by omega), Real.exp_add]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 5) (Real.exp_pos r).le
  linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]
lemma box_bound (hr : 0 ≤ r) (x : Box r) : ‖x.val‖ ≤ exp (r+1) := by
  have h := abs_le.mpr (Finset.mem_Icc.mp x.property)
  change |(x.val : ℝ)| ≤ _
  apply le_trans (b := (⌈exp r⌉ : ℝ))
  · exact_mod_cast h
  · rw [Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
    linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]
lemma card_carry (e : Layout) : (Fintype.card e.Carry : ℝ) ≤ exp (5 * e.s + 5) :=
  card_box (by positivity)
lemma carry_bound (x : e.Carry) : ‖x.val‖ ≤ exp (5 * e.s + 1) :=
  box_bound (by positivity) x
public def mkCarry (e : Layout) {x : ℤ} (h : ‖x‖ ≤ exp (5 * e.s)) : e.Carry :=
  box h
public instance : Nonempty e.Carry := ⟨mkCarry e (x := 0) (by rw [norm_zero]; positivity)⟩
public structure Tile (e : Layout) (r : ℝ) where
  frame : GL e.B ℤ
  carry : e.B → ℤ
  guess : e.Carry
  frame_bnd : GLBound r frame
  carry_bnd : VecSmall r carry
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Tile.ext : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {r : ℝ} {x y : e.Tile r}, Eq.{1} x.frame y.frame → Eq.{1} x.carry y.carry → Eq.{1} x.guess y.guess → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2 _h3; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Tile.ext_iff : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {r : ℝ} {x y : e.Tile r}, Eq.{1} x y ↔ Eq.{1} x.frame y.frame ∧ Eq.{1} x.carry y.carry ∧ Eq.{1} x.guess y.guess := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1, _h2⟩; exact _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Tile.ext _h0 _h1 _h2⟩
public def tileEmb (e : Layout) (r) :
    e.Tile r ↪ ((e.B × e.B) ⊕ e.B → Box r) × e.Carry where
  toFun t := (Sum.elim (fun ij => box (t.frame_bnd.mat ij.1 ij.2))
    (fun i => box (t.carry_bnd i)), t.guess)
  inj' _ _ h :=
    Tile.ext (Units.ext (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inl (i,j)))))
    (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inr i)))
    (congrArg Prod.snd h)
public instance : Fintype (e.Tile r) := Fintype.ofInjective _ (tileEmb e r).injective
lemma card_tile (e : Layout) (hr : 0 ≤ r) :
    (Fintype.card (e.Tile r) : ℝ) ≤
      exp (((Fintype.card e.B : ℝ)^2 + Fintype.card e.B) * (r+5) + (5 * e.s + 5)) := by
  apply le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (tileEmb e r).injective))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_pow, Real.exp_add, sq, ← Nat.cast_mul, ← Nat.cast_add,
    Real.exp_nat_mul]
  gcongr
  · exact card_box hr
  · exact card_carry _
end Layout
section SawVec
variable {n : ℕ}
public def sawVec (r : ℝ) (x : B → ZMod n) (i : B) : ℤ :=
  saw ⌈exp r⌉₊ (x i)
variable [NeZero n]
lemma sawVec_bound (r : ℝ) (x : B → ZMod n) :
    VecSmall (-r) (frac n (sawVec r x)) := by
  intro i
  rw [norm_frac, Real.exp_neg, div_le_iff₀ (by exact_mod_cast NeZero.pos n),
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (abs_nonneg _))
  exact_mod_cast (abs_saw_mul_lt (k := ⌈exp r⌉₊) (by positivity) (x i)).le
lemma mostly_sawVec [Fintype B] [Nonempty B] {I : Type*} [Fintype I] (hr : 0 ≤ r)
    (p : Equiv.Perm I) (x : I → B → ZMod n) (t : I → B → ℤ)
    (hx : ∀ i, x (p i) = x i + reduce n (t i)) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, VecSmall s (frac n (t i))) :
    Mostly (exp (log (Fintype.card B) + (r + 1 + s)))
      (fun i => sawVec r (x (p i)) = sawVec r (x i) + t i) := by
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_add]
  suffices ∀ j : B, Mostly (exp (r+1) * exp s)
      (fun i => sawVec r (x (p i)) j = sawVec r (x i) j + t i j) from
    (mostly_forall this).imp (fun _ h => funext h)
  intro j
  refine (mostly_saw (k := ⌈exp r⌉₊) (by positivity) p (fun i => x i j) (fun i => t i j)
    (fun i => congrFun (hx i) j) (by simp [ht])
    (δ := exp s) (fun i => by simpa only [norm_frac] using hb i j)).mono ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
  linarith [Nat.ceil_lt_add_one (Real.exp_pos r).le, Real.one_le_exp hr]
end SawVec
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)
public def bits (s : ℕ) (B : ℝ) : ℝ := 2 ^ s * B
public structure WorldBounds (s : ℕ) (p : Nat.Primes) (B : ℝ)
    (b : Type) [Fintype b] : Prop where
  valid : (cfg s p B).Valid b
  validAmp : (cfg s p B).ValidAmp (ampFrame s) (ampU s B)
  cap_margin : exp ((s:ℝ)^40) * (cfg s p B).goodPrec ≤ hcap s B
  log_alphabet : log (alphabet s) ≤ exp s
  log_level : log (level s p) ≤ exp s
  fixed_lift : (2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s p
  ell : 10 * bits s B + log (level s p) ≤ overhead s B
  ample : overhead s B ≤ precision s * B
  plane : (lastWidth s:ℝ) ≤ (cfg s p B).planeCount
  tiny : (primary s p:ℝ) * 2^s / level s p ≤ (cfg s p B).tiny
  step : (cfg s p B).stepPrec (hcap s B) + bits s B ≤ precision s * B
  grid : ((cfg s p B).D b : ℝ) ≤ (alphabet s:ℝ)^100
  ampLift : ((cfg s p B).D b : ℝ) * 2^s / level s p ≤ exp (-100 * ampFrame s)
public def WorldScales : Prop :=
  ∀ᶠ s in Filter.atTop,
    ∀ (p : Nat.Primes), p.val ≤ s →
    ∀ B : ℝ, 1 ≤ B →
    ∀ (b : Type) [Fintype b] [Nonempty b], Fintype.card b ≤ s →
      WorldBounds s p B b
end OAI.NumberTheory.Transcendence.LoopD
end
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Arith
open Real (exp log)
theorem Charge.of_tuple_arch {ι : Type*} [Finite ι] (x : ι → qbar)
    {H C : ℝ} (hC : 0 ≤ C) (hH : affineHeight x + C ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v (r + v.arch C)) :
    Charge H Bound := by
  have hx := Set.finite_range x
  refine ⟨fun v => v.logsAff x + v.arch C,
    (Emb.light_logsAff hx).add (Emb.light_arch C),
    fun v => add_nonneg (v.logsAff_nonneg hx) (v.arch_nonneg hC), ?_, ?_⟩
  · rwa [Emb.mean_add, Emb.mean_logsAff hx, Emb.mean_arch]
  intro v
  exact h v _ (v.logsAff_nonneg hx)
    (fun i => (v.norm_cHom _).le.trans (v.abv_le_exp_logsAff hx i))
theorem Charge.of_tuple {ι : Type*} [Finite ι] (x : ι → qbar)
    {H : ℝ} (hH : affineHeight x ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v r) :
    Charge H Bound := by
  apply Charge.of_tuple_arch x (le_refl 0) (by simpa using hH)
  intro v r hr hx
  simpa using h v r hr hx
variable {τ b : Type} [Fintype τ] [Fintype b]
    {c : Config} {F : Matrix τ b qbar} {l : Labels b c}
theorem family_valid_tuple {ι : Type} [Finite ι] (x : ι → qbar)
    (idx : τ → b → ι) (hF : ∀ i j, F i j = x (idx i j))
    (h : affineHeight x + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid := by
  have hC : 0 ≤ log (Fintype.card τ) + log (Fintype.card b) + 1 :=
    add_nonneg (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      zero_le_one
  apply Charge.of_tuple_arch x hC (by simpa only [← add_assoc] using h)
  intro v r _ hx u hu s j
  have hF' : ∀ i j, ‖v.cHom (F i j)‖ ≤ exp r := by
    simpa only [hF] using fun i j => hx (idx i j)
  by_cases hv : v.base = none
  · simpa only [Emb.arch, if_pos hv, ← add_assoc] using family_bound v.cHom hF' hu s j
  · have := completedAt.isUltrametricDist hv
    simpa only [Emb.arch, if_neg hv, add_zero] using family_bound_ultra v.cHom hF' hu s j
theorem family_valid
    (h : affineHeight (fun i : τ × b => F i.1 i.2)
      + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid :=
  family_valid_tuple _ Prod.mk (fun _ _ => rfl) h
theorem graph_valid {f : b → qbar}
    (h : affineHeight f + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (graph c f l).Valid := by
  apply family_valid_tuple f (fun _ j => j) (fun _ _ => rfl)
  simpa using h
end OAI.NumberTheory.Transcendence.Mobile
namespace OAI.NumberTheory.Transcendence.LoopD
open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)
variable {s : ℕ} {p : Nat.Primes} {B : ℝ} {b : Type}
lemma le_bits (s : ℕ) (hB : 1 ≤ B) : B ≤ bits s B :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
lemma s_le_bits (s : ℕ) (hB : 1 ≤ B) : (s:ℝ) ≤ bits s B := by
  have h : (s:ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  exact h.trans (le_mul_of_one_le_right (by positivity) hB)
lemma log_card_le [Fintype b] (h : Fintype.card b ≤ s)
    (hpos : 0 < Fintype.card b) : log (Fintype.card b) ≤ s :=
  (Real.log_le_self (by positivity)).trans (Nat.cast_le.mpr h)
lemma WorldBounds.ten [Fintype b] (h : WorldBounds s p B b) :
    10 * bits s B ≤ (cfg s p B).ℓ := by
  have : 1 ≤ (level s p : ℝ) := by exact_mod_cast NeZero.one_le
  exact (le_add_of_nonneg_right (Real.log_nonneg this)).trans h.ell
lemma mass_degree {d : ℕ} (hd : 0 < d) (hds : d ≤ 2^s) :
    (cfg s p B).mass ≤ (d : ℝ)⁻¹ := by
  change exp (-((s:ℝ)^2)) ≤ _
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  calc
    (d:ℝ) ≤ 2 ^ s := by exact_mod_cast hds
    _ ≤ exp 1 ^ s := by
      gcongr
      linarith only [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) s
lemma primary_le : primary s p ≤ level s p :=
  Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)
section Multiples
public def multiple (t : ℕ) (v : b → ℤ) : b → ℤ :=
  fun i => t * v i
lemma reduce_multiple (n t : ℕ) (v : b → ℤ) :
    reduce n (multiple t v) = fun i => t * (v i : ZMod n) := by
  funext i
  simp only [reduce, multiple, Int.cast_mul, Int.cast_natCast]
lemma norm_frac_multiple (n t : ℕ) (v : b → ℤ) (i : b) :
    ‖frac n (multiple t v) i‖ = t * ‖v i‖ / n := by
  simp [frac, multiple, Int.norm_eq_abs]
variable [Fintype b] [DecidableEq b]
    (P : GL b ℂ) (f : b → qbar) (v : b → ℤ)
lemma read_frac (n t : ℕ) :
    (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple t v)) =
      (t / (n : ℂ)) * reading P f v := by
  have hf : frac n (multiple t v) = (t / (n : ℂ)) • (fun i => (v i : ℂ)) := by
    funext i
    simp only [frac, multiple, Int.cast_mul, Int.cast_natCast,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf, mulVec_smul, dotProduct_smul]
  rfl
lemma separation {n : ℕ} [NeZero n] {j k : ℕ} (h : j ≠ k) {a q : ℝ}
    (ha : a + log n ≤ q)
    (hr : exp q ≤ ‖reading P f v‖) :
    exp a ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple j v)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple k v))‖ := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [read_frac, read_frac, ← sub_mul, ← sub_div, div_mul_eq_mul_div,
    norm_div, norm_mul, Complex.norm_natCast]
  apply (le_div_iff₀ hn).mpr
  have h1 := Real.exp_le_exp.mpr ha
  rw [Real.exp_add, Real.exp_log hn] at h1
  refine h1.trans (hr.trans (le_mul_of_one_le_left (norm_nonneg _) ?_))
  have hd : 1 ≤ |(j : ℤ) - k| := by rw [le_abs]; omega
  rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast k,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hd
end Multiples
variable [Fintype b] [DecidableEq b]
    {P : GL b ℂ} {f : b → qbar} {e : b → ℤ}
lemma WorldBounds.graph_tiny (h : WorldBounds s p B b)
    {H : ℝ} (hH : H ≤ hcap s B)
    {σ : GQ} (hσ : conjHom σ ∘ f = refHom ∘ f)
    {i : b} (hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖)
    (he : ∀ i, ‖e i‖ ≤ 2 ^ s)
    (htiny : ‖reading P f e‖ ≤ exp (-(precision s * B)))
    {g : GL b (ZMod ((cfg s p B)).n)}
    {l l' : Labels b (cfg s p B)}
    (t : Sample b (cfg s p B) → ℕ) (ht : ∀ a, t a ≤ primary s p)
    (ht' : ∀ a, g.val *ᵥ l a + reduce ((cfg s p B)).n (multiple (t a) e) = l' a) :
    Tiny (graph (cfg s p B) f l) (graph (cfg s p B) f l') P H σ g := by
  have hin : (refHom ∘ f) i ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hi)
  have hf : f ≠ 0 := Function.ne_iff.mpr ⟨i, (map_ne_zero refHom).mp hin⟩
  intro u _
  let desired (a : Sample b (cfg s p B)) :=
    (graph (cfg s p B) f l).atPlace (conjHom σ) u a - P.val *ᵥ frac ((cfg s p B)).n (multiple (t a) e)
  choose v hv _ hnorm using fun a => correct (desired a) hin
  obtain ⟨u', hu'⟩ := graph_surj refHom l' hf hv
  refine ⟨u', fun a => multiple (t a) e, ht', ?_, ?_⟩
  · intro a j
    rw [norm_frac_multiple]
    apply le_trans _ h.tiny
    rw [cfg_n]
    gcongr
    · exact ht a
    · exact he j
  intro a j
  rw [hu']
  apply (hnorm a j).trans
  have hz := graph_dot (conjHom σ) u a
  rw [hσ] at hz
  unfold desired
  rw [dotProduct_sub, hz, zero_sub, read_frac,
      norm_div, norm_neg, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hn : 0 < (((cfg s p B)).n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (level s p))
  have ht1 : (t a : ℝ) / ((cfg s p B)).n ≤ 1 :=
    (div_le_one hn).mpr (Nat.cast_le.mpr ((ht a).trans primary_le))
  calc
    _ ≤ (1 * exp (-(precision s * B))) / exp (-(bits s B)) := by gcongr
    _ ≤ _ := by
      rw [one_mul, ← Real.exp_sub, Real.exp_le_exp]
      have hstep : ((cfg s p B)).stepPrec H ≤ ((cfg s p B)).stepPrec (hcap s B) := by
        unfold Config.stepPrec
        gcongr
      linarith only [hstep, h.step]
lemma functional_ne {q : ℝ} (h : exp q ≤ ‖reading P f e‖) : f ≠ 0 := by
  intro hf
  have : reading P f e = 0 := by simp [reading, hf, dotProduct]
  rw [this, norm_zero] at h
  exact (Real.exp_pos q).not_ge h
variable {K : IntermediateField ℚ ℂ}
section
omit [DecidableEq b]
lemma Admissible.dim (a : Admissible s K B f e) : Fintype.card b ≤ s :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans a.dim_le
lemma Admissible.conj (a : Admissible s K B f e) {σ : GQ} (h : σ ∈ GK K) :
    conjHom σ ∘ f = refHom ∘ f := by
  funext i
  exact congrArg refHom ((mem_GK K).mp h _ (a.defined_over i))
lemma Admissible.valid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (l : Labels b (cfg s p B)) : (graph (cfg s p B) f l).Valid :=
  graph_valid (by
    linarith only [le_bits s a.height_ge, s_le_bits s a.height_ge, h.ten,
      a.height_ge, a.height_le, log_card_le a.dim h.valid.b_pos])
end
variable [NumberField K]
section
omit [DecidableEq b]
lemma Admissible.joint (a : Admissible s K B f e) :
    jointDegree f * affineHeight f ≤ bits s B := by
  have h : jointDegree f ≤ 2 ^ s := by
    rw [← jointDegree_map refHom f]
    exact (jointDegree_le_of_mem K a.defined_over).trans a.field_le
  exact mul_le_mul (by exact_mod_cast h) a.height_le (affineHeight_nonneg _) (by positivity)
lemma Admissible.norm_le (a : Admissible s K B f e) (i : b) :
    ‖refHom (f i)‖ ≤ exp (bits s B) :=
  (Emb.abv_le_affineHeight ⟨none, refHom⟩ (Set.finite_range f) i).trans
    (Real.exp_le_exp.mpr a.joint)
end
lemma Admissible.grid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (hP : GLBound (bits s B) P) {r U q : ℝ}
    (hr : r ≤ bits s B)
    (hq : (bits s B - U) + log (level s p) ≤ q)
    {v : b → ℤ}
    (hlift : ∀ i, ((cfg s p B)).D b * ‖v i‖ / level s p ≤ exp r)
    (hread : exp q ≤ ‖reading P f v‖)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧ (graph (cfg s p B) f l).GridAligned P r U := by
  obtain ⟨l, hm, hg⟩ := exists_good_graph hr
    (a.height_ge.trans (le_bits s a.height_ge))
    ((log_card_le a.dim h.valid.b_pos).trans (s_le_bits s a.height_ge))
    h.ten hP (functional_ne hread) a.norm_le (fun j => multiple j.val v)
    (fun j i => by
      rw [norm_frac_multiple]
      apply le_trans _ (hlift i)
      rw [cfg_n]
      gcongr
      exact j.isLt.le)
    (fun _ _ hj => separation _ _ _ (Fin.val_ne_of_ne hj) hq hread)
  refine ⟨l, fun x => ?_, hg⟩
  obtain ⟨j, hj⟩ := hm x
  rw [hj, reduce_multiple]
  exact hW _
lemma ordinary_grid {v : b → ℤ} (test : Test s p K P B f e v)
    (h : WorldBounds s p B b) (hP : GLBound (bits s B) P)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧ (graph (cfg s p B) f l).Good P := by
  obtain ⟨l, hm, hg⟩ := (admissible_of_test test).grid h hP
    (s_le_bits s test.height_ge) (U := ((cfg s p B)).ℓ) (q := -B) (by
      rw [cfg_ell]
      linarith only [le_bits s test.height_ge, test.height_ge, h.ell])
    (fun i => by
      have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (level s p))
      apply le_trans _ (Real.one_le_exp (by positivity))
      rw [div_le_one hn, mul_comm]
      exact (mul_le_mul_of_nonneg_left h.grid (norm_nonneg _)).trans (test.lift_le i))
    test.separation hW
  exact ⟨l, hm, hg.good⟩
lemma Admissible.amp_grid (a : Admissible s K B f e)
    (hread : ‖reading P f e‖ = exp (-(precision s * B)))
    (h : WorldBounds s p B b) (hP : GLBound (bits s B) P)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (e i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧
      (graph (cfg s p B) f l).GoodAmp P (ampFrame s) (ampU s B) := by
  change ∃ l : Labels b (cfg s p B), _ ∧
    (graph (cfg s p B) f l).GridAligned P (-100 * ampFrame s) (ampU s B)
  have h0 : 0 ≤ bits s B := le_trans zero_le_one (a.height_ge.trans (le_bits s a.height_ge))
  apply a.grid h hP _ _ _ hread.ge hW
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (le_trans (by positivity) h.validAmp.frame)) h0
  · unfold ampU
    linarith only [h0, h.ample, h.ell]
  · intro i
    apply le_trans _ h.ampLift
    gcongr
    exact a.impulse_le i
lemma WorldBounds.terminal (h : WorldBounds s p B b)
    (hf : f ≠ 0)
    {W : Set (b → ZMod (level s p))} (hw : W.ncard ≤ lastWidth s)
    {l : Labels b (cfg s p B)} (hm : ∀ a, l a ∈ W)
    (σ : GQ) (g : GL b (ZMod ((cfg s p B)).n)) :
    Terminal (graph (cfg s p B) f l) P σ g := by
  classical
  intro u _
  let normal := conjHom σ ∘ f
  let lift x := Layout.vals (g.val *ᵥ x)
  let response x := normal ⬝ᵥ (P.val *ᵥ frac ((cfg s p B)).n (lift x))
  refine ⟨fun a => lift (l a), normal ᵥ* P.val, W.toFinset.image response,
    fun a => Layout.reduce_vals _,
    fun a => (Layout.vals_bound _).mono (by unfold Config.frameBound; positivity), ?_, ?_, ?_⟩
  · intro h0
    apply postcomp_ne_zero (conjHom σ) hf
    have h1 := congrArg (· ᵥ* P⁻¹.val) h0
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul] using h1
  · rw [Set.ncard_eq_toFinset_card'] at hw
    exact (Nat.cast_le.mpr (Finset.card_image_le.trans hw)).trans h.plane
  · intro a
    rw [← dotProduct_mulVec, P_sumPoint, dotProduct_add]
    unfold normal
    rw [graph_dot, zero_add]
    exact Finset.mem_image.mpr ⟨l a, Set.mem_toFinset.mpr (hm a), rfl⟩
variable {J : Type} [Fintype J] [DecidableEq J]
lemma WorldBounds.collapse (h : WorldBounds s p B b)
    {w : World b (cfg s p B) J} {gal : GK K →* GL b (ZMod (level s p))}
    (input : WorldInputs w gal)
    (a : Admissible s K B f e) (hf : f ≠ 0)
    (htiny : ‖reading (w.P false) f e‖ ≤ exp (-(precision s * B)))
    {d : ℕ} {W} (win : Win s p K gal e d W)
    {l : Labels b (cfg s p B)} (hm : ∀ x, l x ∈ W) :
    Collapse w (graph (cfg s p B) f l) d := by
  obtain ⟨i, hne : f i ≠ 0⟩ := Function.ne_iff.mp hf
  have hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg a.joint)).trans
      (Emb.le_abv_affineHeight ⟨none, refHom⟩ (Set.finite_range f) hne)
  induction d generalizing W l with
  | zero =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, input.localizes,
      (Often.fixing K).mono (mass_degree Module.finrank_pos a.field_le)
        (fun σ hσ => ⟨_, input.remarks ⟨σ, hσ⟩, h.terminal hf win hm σ _⟩)⟩
  | succ d ih =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, .inl ⟨input.localizes, win.mono le_rfl ?_⟩⟩
    rintro σ ⟨hσ, W', win', hall⟩
    choose t ht ht' using fun x => hall (l x) (hm x)
    let l' : Labels b (cfg s p B) :=
      fun x => (gal ⟨σ, hσ⟩).val *ᵥ l x + reduce ((cfg s p B)).n (multiple (t x) e)
    have hm' (x) : l' x ∈ W' := by simpa only [l', reduce_multiple] using ht' x
    exact ⟨_, _, input.remarks ⟨σ, hσ⟩,
      h.graph_tiny input.capped (a.conj hσ) hi a.impulse_le htiny t ht (fun _ => rfl),
      ih win' hm'⟩
lemma depth_le {x : ℝ} (h : x ≤ exp ((s:ℝ)^2)) : x ≤ ((cfg s p B)).maxDepth := by
  change x ≤ exp (2 * (s:ℝ)^2)
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (s:ℝ)]))
theorem WorldLaw.assemblyStep (m : MobilePrinciple)
    (scales : WorldScales) : WorldLaw := by
  obtain ⟨S, obstruction⟩ := m
  filter_upwards [scales, Filter.eventually_ge_atTop S] with s scale hs
  intro p B K _ b _ _ J _ _ _ w gal input good f e v test d hd W contain win
  have : Nonempty b := ⟨w.r⟩
  have a := admissible_of_test test
  have h := scale p test.prime_le B a.height_ge b a.dim
  obtain ⟨l, hm, hg⟩ := ordinary_grid test h
    ((input.valid.P_bound false).mono (s_le_bits s a.height_ge)) contain
  exact obstruction b _ hs h.valid J input.card_le w _ good hg d (depth_le hd)
    (h.collapse input a (functional_ne test.separation) test.tiny win hm)
theorem AmpLaw.assemblyStep (m : AmpPrinciple)
    (reach : ReachLaw) (scales : WorldScales) : AmpLaw := by
  obtain ⟨S, obstruction⟩ := m
  filter_upwards [reach, scales, Filter.eventually_ge_atTop S] with s control scale hs
  intro p B K _ b _ _ J _ _ _ w gal hp cont input good f e a heq
  have : Nonempty b := ⟨w.r⟩
  have h := scale p hp B a.height_ge b a.dim
  obtain ⟨d, hd, win⟩ := control p hp K a.field_le b a.dim_le gal cont e
  let W := {x : b → ZMod (level s p) |
    (fun i => project s p (x i)) ∈ reachable s p K gal e}
  obtain ⟨l, hm, hg⟩ := a.amp_grid heq h
    ((input.valid.P_bound false).mono (s_le_bits s a.height_ge)) (W := W)
    (fun t => project_mul_mem self_mem_reachable t)
  exact obstruction b _ hs h.valid _ _ h.validAmp J input.card_le w _ good hg d (depth_le hd)
    (h.collapse input a (functional_ne heq.ge) heq.le win hm)
end OAI.NumberTheory.Transcendence.LoopD
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
public def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
public def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
public def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}
section Graded
variable [CommSemiring R]
lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))
lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb
lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n
lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _
lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)
end Graded
section Seminorm
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}
lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n
lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)
open scoped NNReal
lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl
lemma sum_le_l1 (v : F) (r : σ → ℝ≥0) [Fintype I]
    {idx : I → σ →₀ ℕ} (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p := by
  classical
  let s := Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]
lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩
lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))
lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)
lemma sum_seminorm_subMat_le [Fintype J] (h1 : v 1 ≤ 1)
    {f : τ → MvPolynomial σ R}
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} (hf : ∀ i, l1 v r (f i) ≤ s i)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))
lemma sum_seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j) * r j) + v (b i) ≤ s i) (m : Mon τ d) :
    ∑ n, v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f := affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m
lemma seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j)) + v (b i) ≤ B) (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)
end Seminorm
section Norm
variable [SeminormedCommRing R]
lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]
lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp
lemma sum_norm_coeff_le [Fintype I] {idx : I → σ →₀ ℕ}
    (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, ‖coeff (idx i) p‖ ≤ ‖p‖ := by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p
lemma sum_norm_coeffVec_le [Finite σ] (d : ℕ) (p : MvPolynomial σ R) :
    ∑ m, ‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p
lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]
lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]
lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
lemma norm_affine_linear_le [Fintype σ] {M : Matrix τ σ R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (i : τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B := by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
variable [NormOneClass R]
lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m
lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)
lemma norm_subMat_le (hB : 0 ≤ B)
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (i : I) (j : J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)
lemma sum_norm_subMat_le (hB : 0 ≤ B) [Fintype J]
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m
lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m
lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m
lemma sum_norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m
lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)
lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)
lemma norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)
end Norm
end OAI.NumberTheory.Transcendence.PolyAction
namespace MvPolynomial
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ R S : Type*} {d : ℕ} {B E : ℝ}
section Seminorm
variable [CommRing R] [CommRing S] {F G : Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v : F} {w : G} {φ : R →+* S} {x y : σ → S}
lemma eval₂Hom_sub_le_l1 {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ r i) (hy : ∀ i, w (y i) ≤ r i)
    (hxy : ∀ i, w (x i - y i) ≤ r i * E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [l1_apply, Finset.sum_mul, Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd : (m.degree : ℝ) ≤ d := by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)
  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh : w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m := by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single, pow_one, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i), ← sub_mul, ← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add, radiusWeight_single, pow_one, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one]
    ring
lemma eval₂Hom_sub_le_pow
    (hφ : ∀ a, w (φ a) ≤ v a) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ B) (hy : ∀ i, w (y i) ≤ B)
    (hxy : ∀ i, w (x i - y i) ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E := by
  have hpos : 0 < B := by positivity
  let b : ℝ≥0 := ⟨B, hpos.le⟩
  have he : 0 ≤ E / B := by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r := fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r := b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one, pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ : ℝ)) * mul_div_cancel₀ E hpos.ne'
end Seminorm
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_eval₂Hom_sub_le_pow {φ : R →+* S} {x y : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp
lemma norm_eval_sub_le_pow {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp
lemma norm_bind₁_sub_le_pow {x y : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := C) (by simp) hB hE hx hy hxy hp
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ I J : Type*} {R : Type*} {d : ℕ} {B E : ℝ}
lemma affine_sub [CommRing R] [Fintype σ]
    (M N : Matrix τ σ R) (b c : τ → R) (i : τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i := by
  simp [affine, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]
variable [SeminormedCommRing R] [NormOneClass R]
lemma norm_monoEval_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E := by
  have hp : (monomial m (1 : R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval, eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp
lemma norm_evalVec_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    (m : Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le
lemma sum_norm_subMat_sub_le [Fintype J] {f g : τ → MvPolynomial σ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hfg : ∀ i, ‖f i - g i‖ ≤ E)
    {out : I → τ →₀ ℕ} {inp : J → σ →₀ ℕ} (hi : Function.Injective inp)
    {i : I} (ho : (out i).degree ≤ d) :
    ∑ j, ‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E := by
  simp only [subMat_apply, ← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)
variable [Fintype σ] {M N : Matrix τ σ R} {b c : τ → R}
lemma sum_norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E := by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub, norm_affine]
lemma norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f := fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open PolyAction MvPolynomial
open scoped MvPolynomialNorm
variable {ι : Type*} [Fintype ι] {d : ℕ}
lemma totalDegree_symPoly_le (m n : Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d := by
  unfold symPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symPoly_le (m n : Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
lemma totalDegree_symInvPoly_le (m n : Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d := by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symInvPoly_le (m n : Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symInvPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g : AGL ι R} {B : ℝ}
lemma norm_sym_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n
lemma norm_sym_inv_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n
end OAI.NumberTheory.Transcendence.AGL
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Span ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {K : Type*} [Field K]
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Det ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {n K : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} {h : ℝ}
section
variable [NormedCommRing K] [NormMulClass K] [Nontrivial K]
theorem MatSmall.norm_det_le (ha : MatSmall h A) :
    ‖A.det‖ ≤ exp (Fintype.card n * (log (Fintype.card n) + h)) := by
  refine le_trans (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue
    (norm : K → ℝ)) ha) ?_
  rw [nsmul_eq_mul, Real.exp_nat_mul, Real.exp_add, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.le_exp_log _) _)
  exact_mod_cast Nat.factorial_le_pow _
theorem MatSmall.adjugate (ha : MatSmall h A) (h0 : 0 ≤ h) :
    MatSmall (Fintype.card n * (log (Fintype.card n) + h)) A.adjugate := by
  intro i j
  rw [adjugate_apply]
  apply MatSmall.norm_det_le
  intro k l
  by_cases hk : k = j
  · rw [hk, updateRow_self, Pi.single_apply]
    split
    · have h1 := (IsAbsoluteValue.toAbsoluteValue (norm : K → ℝ)).map_one
      exact le_trans h1.le (Real.one_le_exp h0)
    · simpa only [norm_zero] using Real.exp_nonneg h
  · rw [updateRow_ne hk]
    exact ha k l
end
theorem MatSmall.inv [NormedField K] (ha : MatSmall h A) (h0 : 0 ≤ h) {b : ℝ}
    (hd : exp (-b) ≤ ‖A.det‖) :
    MatSmall (b + Fintype.card n * (log (Fintype.card n) + h)) A⁻¹ := by
  rw [Matrix.inv_def]
  apply (ha.adjugate h0).smul
  rw [Ring.inverse_eq_inv, norm_inv]
  simpa only [one_div, Real.exp_neg, inv_inv] using one_div_le_one_div_of_le (Real.exp_pos _) hd
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Engine ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)
namespace Engine
section
irreducible_def small (s : ℕ) : ℕ := 2^(s^120)
irreducible_def large (s : ℕ) : ℕ := 2^(s^11000)
irreducible_def jets (s : ℕ) (B : ℝ) : ℕ :=
  ⌈precision s * B / exp ((s:ℝ)^100)⌉₊
public def cost (ι : Type) [Fintype ι] (d : ℕ) (H : ℝ) : ℝ :=
  d * (card ι + H)
public def regCost (ι : Type) [Fintype ι] (c : Config) (H : ℝ) : ℝ :=
  cost (ι ⊕ ι ⊕ ι) (c.D ι) H
public def actionCost (ι : Type) [Fintype ι] (s : ℕ) : ℝ :=
  (s:ℝ) + s + log (card ι) + s + log (card ι)
public structure Bounds (ι : Type) [Fintype ι] (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) : Prop where
  n_ge : 2 ≤ level s p
  lo_ge : 2 ≤ small s
  lo_ge' : d ≤ small s
  hi_ge : small s ≤ large s
  comparison : cost ι d C ≤ s
  probe : cost ι d d ≤ s
  reads_inv : card (Mon ι d) * (log (card (Mon ι d)) + cost ι d d) ≤ s
  degree : (cfg s p B).D (Mon ι d) * d ≤ large s
  complexity : regCost (Mon ι d) (cfg s p B) (cost ι d 0) ≤ large s
  jets_ge : B ≤ jets s B
  jets_poly : (level s p * large s * large s)^c ≤ jets s B
  aux : ((level s p : ℝ) * large s)^c * jets s B ≤ exp (overhead s B)
  h_ge : (cfg s p B).goodPrec ≤ hcap s B
  height : (c:ℝ) * jets s B * log ((level s p : ℝ) * large s * large s) ≤ hcap s B
  good : (cfg s p B).goodPrec ≤ jets s B
  action : regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) + 1 ≤ ampU s B
  rank : (small s : ℝ)⁻¹ ≤ (cfg s p B).rankRatio
  lo_frame : cost ι d (c * log (small s)) ≤ (cfg s p B).frameBound
  lo_loc : (cfg s p B).stepPrec (hcap s B) ≤ (small s : ℝ) * jets s B
  hi_frame : cost ι d (c * log (large s)) ≤ ampFrame s
  hi_loc : (alphabet s : ℝ)^100 * ampU s B ≤ (large s : ℝ) * jets s B
public def EngineScales : Prop :=
  ∀ (ι : Type) [Fintype ι] (C c S : ℕ),
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s → S ≤ s ∧
      ∀ p : Nat.Primes, p.val ≤ s → ∀ B : ℝ, 1 ≤ B → Bounds ι C c d s p B
end
variable {ι : Type} [Fintype ι] {d : ℕ} {H : ℝ}
lemma cost_nonneg (h : 0 ≤ H) : 0 ≤ cost ι d H := by
  unfold cost
  positivity
lemma card_le_cost (h : 0 ≤ H) :
    (card (Mon ι d) : ℝ) ≤ exp (cost ι d H) := by
  have h' : (d + 1 : ℝ) ^ card ι ≤ exp ((card ι : ℝ)*d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  refine le_trans (by exact_mod_cast Mon.card_le ι d) (h'.trans (Real.exp_le_exp.mpr ?_))
  unfold cost
  rw [mul_comm]
  gcongr
  exact le_add_of_nonneg_right h
lemma le_cost :
    ((card ι + 1) * exp H)^d ≤ exp (cost ι d H) := by
  rw [cost, Real.exp_nat_mul, Real.exp_add]
  gcongr
  exact Real.add_one_le_exp _
variable [DecidableEq ι]
lemma rep_bound {R : Type} [SeminormedCommRing R] [NormOneClass R] {g : AGL ι R}
    (h : 0 ≤ H) (hg : ∀ j, ‖g.coord j‖ ≤ exp H) :
    GLBound (cost ι d H) (rep d g) := by
  constructor <;> intro i j
  · rw [val_rep]
    exact (AGL.norm_sym_inv_le (Real.one_le_exp h) hg j i).trans le_cost
  · rw [← map_inv, val_rep, inv_inv]
    exact (AGL.norm_sym_le (Real.one_le_exp h) hg j i).trans le_cost
lemma shift_bound {x : ι → ℤ} (hx : ∀ i, (x i).natAbs ≤ d) :
    GLBound (cost ι d d) (rep d (AGL.shift x)) := by
  have h (i) : ‖x i‖ ≤ exp d := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact (Nat.cast_le.mpr (hx i)).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  apply rep_bound (by positivity)
  rintro (⟨i, j⟩ | ⟨i, j⟩ | ⟨i⟩ | ⟨i⟩)
  · by_cases hij : i = j <;> simp [AGL.coord, one_apply, hij, Real.exp_nonneg]
  · by_cases hij : i = j <;> simp [AGL.coord, one_apply, hij, Real.exp_nonneg]
  · exact h _
  · simpa [AGL.coord, ← AGL.shift_neg] using h i
section
variable {c : Config}
omit [Fintype ι] in
lemma blocks {R : Type} [CommRing R] (P : R → Prop) (p0 : P 0) (p1 : P 1)
    {M : Matrix ι ι R} (hM : ∀ i j, P (M i j)) :
    ∀ i j : ι ⊕ ι ⊕ ι, P (fromBlocks M 0 0 1 i j)
  | .inl i, .inl j => hM i j
  | .inl _, .inr _ => p0
  | .inr _, .inl _ => p0
  | .inr i, .inr j => by
    by_cases h : i = j
    · simpa [h] using p1
    · simpa [one_apply, h] using p0
lemma reg_bound {R : Type} [SeminormedCommRing R] [NormOneClass R]
    {M : Matrix ι ι R} (h : 0 ≤ H) (hM : MatSmall H M) :
    MatSmall (regCost ι c H) (registerMat c M) := by
  have h0 : ‖(0:R)‖ ≤ exp H := by rw [norm_zero]; positivity
  have h1 : ‖(1:R)‖ ≤ exp H := by rw [norm_one]; exact Real.one_le_exp h
  intro i j
  refine le_trans ?_ le_cost
  apply norm_affMat_le (Real.one_le_exp h) _ (fun _ => h0)
  exact blocks (fun x => ‖x‖ ≤ exp H) h0 h1 hM
lemma reg_degree {σ : Type} {k : ℕ} {M : Matrix ι ι (MvPolynomial σ ℤ)}
    (hM : ∀ i j, (M i j).totalDegree ≤ k) (i j) :
    (registerMat c M i j).totalDegree ≤ c.D ι * k :=
  totalDegree_affMat_le
    (blocks (fun p : MvPolynomial σ ℤ => p.totalDegree ≤ k) (by simp) (by simp) hM)
    (by simp) i j
lemma map_reg {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix ι ι R) :
    (registerMat c M).map φ = registerMat c (M.map φ) := by
  simp [registerMat, map_affMat_linear, fromBlocks_map]
public def request (d : ℕ) (c : Config) :
    AGL ι ℂ →* Matrix (Joint (Mon ι d) c) (Joint (Mon ι d) c) ℂ where
  toFun g := registerMat c (rep d g).val
  map_one' := by simp [registerMat, fromBlocks_one]
  map_mul' g h := by simp [registerMat, ← affMat_mul_linear, fromBlocks_multiply]
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma request_small {A : ℕ} (hd : c.D (Mon ι d) * d ≤ A)
    (h : regCost (Mon ι d) c (cost ι d 0) ≤ A) : SmallRep A (request (ι := ι) d c) := by
  have h0 : 0 ≤ cost ι d 0 := cost_nonneg le_rfl
  have h' := Real.exp_le_exp.mpr h
  refine ⟨(card_le_cost h0).trans h', ?_⟩
  intro i j
  refine ⟨registerMat c (AGL.symInvPoly ι d)ᵀ i j, ?_, ?_, ?_⟩
  · refine (reg_degree ?_ i j).trans hd
    exact fun i j => AGL.totalDegree_symInvPoly_le j i
  · rw [← MvPolynomial.norm_eq_sum]
    refine (reg_bound h0 ?_ i j).trans h'
    intro i j
    refine (AGL.norm_symInvPoly_le j i).trans ?_
    simpa only [Real.exp_zero, mul_one] using le_cost (ι := ι) (d := d) (H := 0)
  · intro g
    change ((registerMat c (AGL.symInvPoly ι d)ᵀ).map
      (MvPolynomial.aeval g.coord).toRingHom) i j = registerMat c (rep d g).val i j
    rw [map_reg, transpose_map, val_rep]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AGL.map_symInvPoly]
end
public def paths (x : Mon ι d → ι → ℤ) (a : Mon ι d) : GL (Mon ι d) ℤ :=
  rep d (AGL.shift (x a))
lemma exists_probes :
    ∃ x : Mon ι d → ι → ℤ, (∀ a i, (x a i).natAbs ≤ d) ∧
      IsUnit (reads 0 (paths x)).det := by
  let G : Finset ℂ := (Finset.range (d+1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hd (i : ι) : MvPolynomial.degreeOf i (1 : MvPolynomial ι ℂ) + d < G.card := by
    simp [G]
  obtain ⟨y, hy, b, hb⟩ := exists_basis_evalVec
    (span_evalVec_grid {y : ι → ℂ | ∀ i, y i ∈ G} (fun _ => G) 1 one_ne_zero hd
      (fun _ h _ => h))
  have h (a : Mon ι d) (i : ι) : ∃ z : ℤ, z.natAbs ≤ d ∧ (z:ℂ) = y a i := by
    obtain ⟨m, hm, e⟩ := Finset.mem_map.mp (hy a i)
    refine ⟨m, ?_, ?_⟩
    · simpa using hm
    · simpa using e
  choose z hz ez using h
  refine ⟨fun a => -(z a), ?_, ?_⟩
  · simpa using hz
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
  convert b.linearIndependent using 1
  ext a i
  change Int.castRingHom ℂ ((rep d (AGL.shift (-z a))).val 0 i) = b a i
  rw [hb, rep_shift_read, map_evalVec]
  simp [ez]
lemma reads_inverse {T : ι → GL ι ℤ} {r : ι}
    (h : 0 ≤ H) (hT : ∀ a, GLBound H (T a)) (hu : IsUnit (reads r T).det) :
    MatSmall (card ι * (log (card ι) + H)) (reads r T)⁻¹ := by
  have hm : MatSmall H (reads r T) := fun a i => (hT a).complex.mat r i
  have hd : exp (-0) ≤ ‖(reads r T).det‖ := by
    let det := (Matrix.of (fun a i => (T a).val r i)).det
    have e : (det : ℂ) = (reads r T).det :=
      (Int.castRingHom ℂ).map_det _
    have hne : det ≠ 0 := by
      intro h
      rw [h, Int.cast_zero] at e
      exact hu.ne_zero e.symm
    rw [← e, neg_zero, Real.exp_zero, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  simpa only [zero_add] using hm.inv h hd
variable {K : IntermediateField ℚ ℂ}
public structure Kit (V : Vertex K ι) (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) where
  bounds : Bounds ι C c d s p B
  comparison : GLBound s (lin d V.P)
  x : Mon ι d → ι → ℤ
  hx : ∀ a i, (x a i).natAbs ≤ d
  unit : IsUnit (reads 0 (paths x)).det
  D : Deck K ι (level s p)
  good : D.Good V c (large s)
  gate : Gate V D (request d (cfg s p B)) 1 c (large s) (large s) (jets s B)
variable {V : Vertex K ι} {C c s : ℕ} {p : Nat.Primes} {B : ℝ}
namespace Kit
variable (t : Kit V C c d s p B)
public abbrev Aux := t.D.H × Fin (jets s B)
public def y (v : Bool) (a : (Mon ι d)) : ι → ℤ :=
  if v then -t.x a else t.x a
lemma y_bound (v a i) : (t.y v a i).natAbs ≤ d := by
  cases v <;> simpa [y] using t.hx a i
public def cube (v : Bool) (a : (Mon ι d)) : Cube ι (large s) :=
  ⟨t.y v a, fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans t.bounds.hi_ge⟩
public def w : World (Mon ι d) (cfg s p B) t.Aux where
  P _ := lin d V.P
  r := 0
  handle _ i := rep d (t.D.frame i.1)
  Param := Unit
  move v a := (t.gate.mat (t.cube v a)).map MvPolynomial.C
  H := hcap s B
lemma atPlace {R : Type} [CommRing R] (σ : qbar →+* R) (u v a) :
    t.w.atPlace σ u v a = (t.gate.mat (t.cube v a)).map σ := by
  ext i j
  exact MvPolynomial.eval₂Hom_C σ u _
lemma valid : t.w.Valid where
  P_bound _ := t.comparison
  reader := lin_reader d V.P
  H_ge := t.bounds.h_ge
  height := by
    apply Charge.of_tuple _ (t.gate.height.trans t.bounds.height)
    intro v h _ hv u _ v' a
    rw [t.atPlace]
    exact fun i j => hv (t.cube v' a, i, j)
lemma card_le : (card t.Aux : ℝ) ≤ exp (overhead s B) := by
  simp only [Aux, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  refine le_trans ?_ t.bounds.aux
  gcongr
  exact_mod_cast t.good.card
lemma remarks (σ : GK K) :
    t.w.Remarks σ (lin d (V.galMod (level s p) σ)) := by
  let g := V.galMod (level s p) σ
  let π : Equiv.Perm t.Aux := (t.D.gal σ).prodCongr (Equiv.refl _)
  have hh (v i) : t.w.handle v (π i) * 1 = lin d g * t.w.handle v i := by
    rw [mul_one]
    change rep d (t.D.frame (t.D.gal σ i.1)) =
      rep d (AGL.linear g) * rep d (t.D.frame i.1)
    rw [t.good.frame_gal, map_mul]
  refine ⟨fun _ => π, ⟨lin d g, 1, hh _, hh _, lin_reader d g⟩, ?_⟩
  intro u hu
  refine ⟨u, hu, fun v a => ?_⟩
  rw [atPlace, atPlace]
  ext i j
  exact congrArg refHom (t.gate.invariant (t.cube v a) σ
    i.1.1 i.1.2 i.2 j.1.1 j.1.2 j.2)
lemma action (v) (g : AGL ι ℤ) :
    request d (cfg s p B) (V.dR g) =
      registerMat (cfg s p B) (t.w.action v (rep d g)).val := by
  refine congrArg (fun a : GL (Mon ι d) ℂ => registerMat (cfg s p B) a.val)
    (show rep d (V.dR g) = t.w.action v (rep d g) from ?_)
  have e : V.dR g =
      AGL.linear V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear V.P)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, ← map_rep]
  rfl
public def T (v : Bool) (a : (Mon ι d)) := rep d (AGL.shift (t.y v a))
public def perm (v : Bool) (a : (Mon ι d)) : Equiv.Perm t.Aux :=
  (t.D.move (t.y v a)).prodCongr (Equiv.refl _)
lemma T_true (a) : t.T true a = (t.T false a)⁻¹ := by
  simp [T, y, AGL.shift_neg]
lemma perm_true (a) : t.perm true a = (t.perm false a).symm := by
  have h0 := t.good.move_add 0 0
  rw [add_zero] at h0
  have h0' : t.D.move 0 = 1 := mul_left_cancel (h0.symm.trans (mul_one _).symm)
  have h : t.D.move (t.y true a) = (t.D.move (t.y false a))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← t.good.move_add]
    simpa [y] using h0'
  unfold perm
  rw [h]
  rfl
lemma T_bound (v a) : GLBound s (t.T v a) :=
  (shift_bound (t.y_bound v a)).mono t.bounds.probe
lemma handle (v a i) :
    t.w.handle (!v) (t.perm v a i) = glCast _ (t.T v a) * t.w.handle v i := by
  change rep d (t.D.frame (t.D.move (t.y v a) i.1)) =
    glCast _ (rep d (AGL.shift (t.y v a))) * rep d (t.D.frame i.1)
  rw [t.good.frame_move, map_mul, glCast, map_rep, AGL.map_shift]
  rfl
lemma ref (u v a) :
    MatSmall (-((jets s B) : ℝ)) (t.w.atPlace refHom u v a - t.w.ideal v (t.T v a) (t.perm v a)) := by
  have e : t.D.ideal V (request d (cfg s p B)) (jets s B) (t.y v a) =
      t.w.ideal v (t.T v a) (t.perm v a) := by
    ext ⟨⟨i,r⟩,i'⟩ ⟨⟨j,r'⟩,j'⟩
    simp [Deck.ideal, World.ideal, perm, t.action v, T]
  rw [← e, t.atPlace]
  simpa only [Nat.cast_one, one_mul] using! t.gate.ref (t.cube v a)
lemma goodAt (u) : t.w.GoodAt u := by
  have rk : 0 ≤ ((cfg s p B)).moveRank (Mon ι d) t.Aux := by
    unfold Config.moveRank Config.rankRatio
    positivity
  have near := fun v a => (t.ref u v a).near.mono rk (neg_le_neg t.bounds.good)
  refine ⟨t.T false, t.perm false, t.T_bound false, ?_, t.handle false, near false, ?_⟩
  · have hT (a) : GLBound (cost ι d d) (paths t.x a) := shift_bound (t.hx a)
    have h0 : 0 ≤ cost ι d d := cost_nonneg (by positivity)
    exact ⟨_, (reads_inverse h0 hT t.unit).mono t.bounds.reads_inv, nonsing_inv_mul _ t.unit⟩
  · intro a
    rw [← t.T_true, ← t.perm_true]
    exact near true a
lemma smallAt (u v a) :
    MatSmall (ampU s B) (t.w.atPlace refHom u v a) := by
  have ha : GLBound (actionCost (Mon ι d) s) (t.w.action v (t.T v a)) :=
    (t.comparison.mul (t.T_bound v a).complex).mul t.comparison.inv
  have ha0 : 0 ≤ actionCost (Mon ι d) s := by
    have hl : 0 ≤ log (card (Mon ι d)) := Real.log_natCast_nonneg _
    unfold actionCost
    positivity
  have hi : MatSmall (regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s)) (t.w.ideal v (t.T v a) (t.perm v a)) := by
    intro i j
    simp only [World.ideal, of_apply]
    split
    · exact reg_bound ha0 ha.mat _ _
    · rw [norm_zero]
      positivity
  have h := (t.ref u v a).add hi
  rw [sub_add_cancel, max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg _))
    (show 0 ≤ regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) from cost_nonneg ha0))] at h
  exact h.mono t.bounds.action
public def frames (R : ℕ) (_v : Bool) (i : t.Aux) : GL (Mon ι d) ℤ := rep d (t.D.tile R i.1)
lemma frames_handle {R : ℕ} (v : Bool) (i j : t.Aux)
    (h : t.D.center R i.1 = t.D.center R j.1) :
    glCast _ (t.frames R (!v) i * (t.frames R v j)⁻¹) =
      t.w.handle (!v) i * (t.w.handle v j)⁻¹ := by
  unfold frames glCast
  rw [map_mul, map_inv, map_rep, map_rep]
  change _ = rep d (t.D.frame i.1) * (rep d (t.D.frame j.1))⁻¹
  unfold Deck.center at h
  rw [inv_mul_eq_iff_eq_mul] at h
  rw [h, map_mul, map_mul, map_inv, mul_assoc, mul_inv_cancel_right]
lemma localAt {R : ℕ} (hl : small s ≤ R) (hu : R ≤ large s) {F P : ℝ}
    (hf : cost ι d (c * log R) ≤ F) (hp : P ≤ (R:ℝ)*(jets s B)) (u) : t.w.LocalAt u F P := by
  have hrs : 0 < (small s : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) t.bounds.lo_ge
  have hr := t.bounds.lo_ge.trans hl
  have hl' : (small s : ℝ) ≤ R := by exact_mod_cast hl
  refine ⟨t.frames R, ?_, ?_⟩
  · intro v i
    have hh : 0 ≤ (c:ℝ)*log R :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    refine (rep_bound hh ?_).mono hf
    intro j
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
      Real.exp_nat_mul, Real.exp_log (hrs.trans_le hl')]
    exact_mod_cast t.good.small hr hu _ _
  intro v a
  obtain ⟨M, hm, near⟩ := t.gate.loc (t.cube v a) hr hu
    (fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans hl)
  choose z hz he using hm
  let U : Matrix t.Aux t.Aux ℂ := .of fun i j => z i.1 i.2 j.1 j.2
  refine ⟨U, fun i j h => t.frames_handle v i j (hz i.1 i.2 j.1 j.2 h), ?_⟩
  have e : M = t.w.fromFrames v (t.frames R) U := by
    ext ⟨⟨i,r⟩,i'⟩ ⟨⟨j,r'⟩,j'⟩
    rw [he, t.action v, map_mul, map_inv]
    rfl
  rw [← e, t.atPlace]
  refine near.mono ?_ (neg_le_neg hp)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_anti₀ hrs hl').trans t.bounds.rank) (by positivity)
lemma inputs : WorldInputs t.w ((lin d).comp (V.galMod (level s p))) where
  card_le := t.card_le
  valid := t.valid
  capped := le_rfl
  localizes u _ := t.localAt le_rfl t.bounds.hi_ge t.bounds.lo_frame t.bounds.lo_loc u
  remarks := t.remarks
lemma goodAmp : t.w.GoodAmp (ampFrame s) (ampU s B) :=
  ⟨0, t.goodAt 0, t.smallAt 0,
    t.localAt t.bounds.hi_ge le_rfl t.bounds.hi_frame t.bounds.hi_loc 0⟩
end Kit
public def Supported (s : ℕ) (p : Nat.Primes) (B : ℝ) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (w : World ι (cfg s p B) J), w.P false = P ∧ WorldInputs w gal ∧
      w.GoodAmp (ampFrame s) (ampU s B)
lemma Kit.supported (t : Kit V C c d s p B) (hb : 1 ≤ B) :
    Supported s p B (lin d V.P) ((lin d).comp (V.galMod (level s p))) := by
  have hm : 1 ≤ jets s B := by exact_mod_cast hb.trans t.bounds.jets_ge
  have : NeZero (jets s B) := ⟨Nat.ne_of_gt hm⟩
  exact ⟨t.Aux, inferInstance, inferInstance, inferInstance, t.w, rfl, t.inputs, t.goodAmp⟩
variable {Q : Prop}
public def Supply (Q : Prop) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧ ∀ B ≥ B₀, Supported s p B P gal
lemma supply_lin (sc : EngineScales) (hv : V.Ready Q) (p : Nat.Primes) (S : ℕ) :
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s →
      S ≤ s ∧ p.val ≤ s ∧ Supply Q (lin d V.P) ((lin d).comp (V.galMod (level s p))) := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ j, ‖(AGL.linear V.P).coord j‖ ≤ exp C := by
    obtain ⟨b, hb⟩ := (Set.finite_range (fun j => ‖(AGL.linear V.P).coord j‖)).bddAbove
    refine ⟨⌈log b⌉₊, fun j => ?_⟩
    exact (hb (Set.mem_range_self j)).trans (Real.le_exp_of_log_le (Nat.le_ceil _))
  obtain ⟨c, _, decks⟩ := hv 1
  obtain ⟨k, hk⟩ := sc ι C c (max S p.val)
  refine ⟨k, fun d s hs => ?_⟩
  obtain ⟨hs, bd⟩ := hk d s hs
  obtain ⟨hs, hp⟩ := max_le_iff.mp hs
  have h₀ := bd p hp 1 le_rfl
  have hi := h₀.lo_ge.trans h₀.hi_ge
  obtain ⟨D, hD⟩ := decks h₀.n_ge hi
  refine ⟨hs, hp, max 1 D.threshold, le_max_left _ _, ?_, ?_⟩
  · intro hQ
    simp [hD.quant hQ]
  intro B hb
  obtain ⟨hb, ht⟩ := max_le_iff.mp hb
  have h := bd p hp B hb
  have ht' : D.threshold ≤ jets s B := by exact_mod_cast ht.trans h.jets_ge
  obtain ⟨g⟩ := hD.gate hi h.jets_poly ht' (request_small h.degree h.complexity)
  obtain ⟨x, hx, hu⟩ := exists_probes (ι := ι) (d := d)
  have cmp := (rep_bound (Nat.cast_nonneg _) hC).mono h.comparison
  exact Kit.supported ⟨h, cmp, x, hx, hu, D, hD.toGood, g⟩ hb
lemma supply_rho [Closure] (sc : EngineScales) (hv : V.Ready Q) (p : Nat.Primes) (S : ℕ) :
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s →
      S ≤ s ∧ p.val ≤ s ∧ Supply Q (rho d V.P) ((rho d).comp (V.galMod (level s p))) := by
  obtain ⟨k, hk⟩ := supply_lin sc (hv.copies ι) p S
  refine ⟨k, fun d s hs => ?_⟩
  have e : (rho d).comp (V.galMod (level s p)) =
      (lin d).comp ((V.copies ι).galMod (level s p)) := by
    refine MonoidHom.ext (fun σ => ?_)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Vertex.copies_galMod]
    rfl
  rw [e]
  exact hk d s hs
lemma continuous_rho (hv : Continuous V.gal) (d s : ℕ) (p : Nat.Primes) :
    Continuous ((rho d).comp (V.galMod (level s p))) :=
  Continuous.comp (g := rho d) continuous_of_discreteTopology (V.continuous_galMod hv _)
end Engine
open Engine
theorem DAmp.assemblyStep [Closure] (sc : EngineScales)
    (law : AmpLaw) : DAmp := by
  obtain ⟨S, hl⟩ := eventually_atTop.mp law
  intro K _ ι _ _ V Q hv hc
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨k, hk⟩ := supply_rho sc hv p S
  refine ⟨k, fun d s hs => ?_⟩
  obtain ⟨hs, hp, B₀, h₀, hQ, sup⟩ := hk d s hs
  refine ⟨B₀, h₀, hQ, ?_⟩
  intro B hB L _ hL
  apply lower_of_ne
  intro B' hB'
  obtain ⟨J, _, _, _, w, e, input, good⟩ := sup B' (hB.trans hB')
  rw [← e]
  let inc := Subgroup.inclusion (GK_antitone hL)
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  exact hl s hs p B' L _ _ w (((rho d).comp (V.galMod (level s p))).comp inc)
    hp ((continuous_rho hc d s p).comp hinc)
    { input with remarks := fun σ => input.remarks (inc σ) } good
end OAI.NumberTheory.Transcendence.LoopD
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual ===
section
section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix MvPolynomial
public def DQual : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex K ι),
  V.Ready False → Continuous V.gal →
  ∀ f : MvPolynomial (ι × ι) K,
    aeval (fun i => V.P.val i.1 i.2) f = 0 →
  ∀ (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K),
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0
theorem DQual.rat (d : DQual) {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    [DecidableEq ι] [Fintype ι] (V : Drive.Vertex K ι)
    (h : V.Ready False) (hc : Continuous V.gal)
    (f : MvPolynomial (ι × ι) ℚ) (hf : aeval (fun i => V.P.val i.1 i.2) f = 0)
    (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0 := by
  rw [← aeval_map_algebraMap K] at hf ⊢
  exact d V h hc _ hf p e σ
end OAI.NumberTheory.Transcendence.LoopD
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Basic ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves
public abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ
@[simp] lemma mem_U {S : Finset ℂ} {z : ℂ} : z ∈ U S ↔ z ∉ S := Iff.rfl
lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl
public abbrev πpath {X : Type*} [TopologicalSpace X] := (Path.Homotopic.Quotient (X := X))
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Plots ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
public abbrev Cn (n : ℕ) := Fin n → ℂ
public inductive Reg where
| smooth
| hol
deriving DecidableEq
namespace Reg
public instance : PartialOrder Reg where
  le i j := i = smooth ∨ j = hol
  le_refl i := by cases i <;> simp
  le_trans i j k := by cases i <;> cases j <;> cases k <;> simp
  le_antisymm i j := by cases i <;> cases j <;> simp
@[simp] lemma smooth_le (k : Reg) : smooth ≤ k := .inl rfl
@[simp] lemma le_hol (k : Reg) : k ≤ hol := .inr rfl
@[simp] lemma not_hol_le_smooth : ¬ hol ≤ smooth := by rintro (h|h) <;> cases h
@[simp] lemma le_smooth {k : Reg} : k ≤ smooth ↔ k = smooth :=
  ⟨(·.antisymm (smooth_le k)), le_of_eq⟩
@[simp] lemma hol_le {k : Reg} : hol ≤ k ↔ k = hol :=
  ⟨(le_hol k).antisymm, fun h => le_of_eq h.symm⟩
end Reg
variable {k l : Reg}
public def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y
namespace SmoothNear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f f' : E → F} {g : F → G} {x : E}
protected lemma contDiffAt (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h
protected lemma eventually (h : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h : SmoothNear f x) : ContinuousAt f x :=
  h.contDiffAt.continuousAt
protected lemma congr (h : SmoothNear f x) (he : f =ᶠ[𝓝 x] f') : SmoothNear f' x :=
  (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2
protected lemma comp (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (g ∘ f) x :=
  (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1
lemma of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  .of_forall (fun _ => h.contDiffAt)
lemma of_analyticAt [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (h : AnalyticAt ℂ f x) : SmoothNear f x :=
  h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
end SmoothNear
section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {f f' : E → F} {g : F → G} {x : E}
public def ModelRegAt (k : Reg) (f : E → F) (x : E) : Prop := match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x
namespace ModelRegAt
protected lemma congr (h : ModelRegAt k f x) (he : f =ᶠ[𝓝 x] f') : ModelRegAt k f' x := by
  cases k
  · exact SmoothNear.congr h he
  · exact AnalyticAt.congr h he
protected lemma comp (hg : ModelRegAt k g (f x)) (hf : ModelRegAt k f x) :
    ModelRegAt k (g ∘ f) x := by
  cases k
  · exact SmoothNear.comp hg hf
  · exact AnalyticAt.comp hg hf
protected lemma const {y : F} : ModelRegAt k (fun _ => y) x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_const
  · exact analyticAt_const
protected lemma id : ModelRegAt k id x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_id
  · exact analyticAt_id
variable [CompleteSpace F]
protected lemma smoothNear (h : ModelRegAt k f x) : SmoothNear f x := by
  cases k
  · exact h
  · exact .of_analyticAt h
protected lemma mono (h : ModelRegAt k f x) (le : l ≤ k) : ModelRegAt l f x := by
  cases l
  · exact h.smoothNear
  · cases Reg.hol_le.mp le; exact h
protected lemma continuousAt (h : ModelRegAt k f x) : ContinuousAt f x :=
  h.smoothNear.continuousAt
protected lemma eventually (h : ModelRegAt k f x) : ∀ᶠ y in 𝓝 x, ModelRegAt k f y := by
  cases k
  · exact SmoothNear.eventually h
  · exact AnalyticAt.eventually_analyticAt h
end ModelRegAt
end
public class Plots (X : Type*) [TopologicalSpace X] where
  PlotAt (k : Reg) {n : ℕ} : (Cn n → X) → Cn n → Prop
  congr {k : Reg} {n : ℕ} {f g : Cn n → X} {x : Cn n} :
    PlotAt k f x → f =ᶠ[𝓝 x] g → PlotAt k g x
  eventually {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ∀ᶠ y in 𝓝 x, PlotAt k f y
  continuousAt {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ContinuousAt f x
  const {k : Reg} {n : ℕ} {x : Cn n} {c : X} : PlotAt k (fun _ => c) x
  mono {k l : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → l ≤ k → PlotAt l f x
  precomp {k : Reg} {m n : ℕ} {f : Cn n → X} {g : Cn m → Cn n} {x : Cn m} :
    PlotAt k f (g x) → ModelRegAt k g x → PlotAt k (f ∘ g) x
export Plots (PlotAt)
namespace Plots.PlotAt
alias congr := Plots.congr
alias eventually := Plots.eventually
alias continuousAt := Plots.continuousAt
alias const := Plots.const
alias mono := Plots.mono
alias precomp := Plots.precomp
end Plots.PlotAt
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]
public def RegAt (k : Reg) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃l : Reg⦄, l ≤ k → ∀ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt l p t → PlotAt l (f ∘ p) t
public abbrev SmoothAt (f : X → Y) (x : X) : Prop := RegAt Reg.smooth f x
public abbrev HolAt (f : X → Y) (x : X) : Prop := RegAt Reg.hol f x
public def RegOn (k : Reg) (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → RegAt k f x
public abbrev SmoothOn (f : X → Y) (s : Set X) : Prop := RegOn Reg.smooth f s
public abbrev HolOn (f : X → Y) (s : Set X) : Prop := RegOn Reg.hol f s
variable {f f' : X → Y} {x : X} {g : Y → Z}
namespace RegAt
protected lemma eventually (h : RegAt k f x) : ∀ᶠ y in 𝓝 x, RegAt k f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h : RegAt k f x) : ContinuousAt f x :=
  (Filter.Eventually.self_of_nhds h).1
lemma comp_plot_of_le {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (le : l ≤ k) (hp : PlotAt l p t) : PlotAt l (f ∘ p) t :=
  (Filter.Eventually.self_of_nhds h).2 le rfl hp
lemma comp_plot {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (hp : PlotAt k p t) : PlotAt k (f ∘ p) t :=
  h.comp_plot_of_le le_rfl hp
protected lemma mono (h : RegAt k f x) (le : l ≤ k) : RegAt l f x :=
  Eventually.mono h fun _ hy => ⟨hy.1, fun _ hl' => hy.2 (hl'.trans le)⟩
lemma smoothAt (h : RegAt k f x) : SmoothAt f x := h.mono (Reg.smooth_le k)
lemma of_holAt (h : HolAt f x) : RegAt k f x := h.mono (Reg.le_hol k)
protected lemma congr (h : RegAt k f x) (he : f =ᶠ[𝓝 x] f') : RegAt k f' x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy he'
  refine ⟨hy.1.congr he', ?_⟩
  rintro _ le _ _ _ rfl hp
  exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')
protected lemma comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
  refine ⟨hg'.continuousAt.comp hf'.continuousAt, ?_⟩
  rintro _ le _ p t rfl hp
  exact hg'.comp_plot_of_le (p := f ∘ p) le (hf'.comp_plot_of_le le hp)
lemma fun_comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (fun y => g (f y)) x :=
  hg.comp hf
lemma regOn (h : RegAt k f x) : ∃ s ∈ 𝓝 x, RegOn k f s :=
  ⟨{y | RegAt k f y}, h.eventually, fun _ hy => hy⟩
end RegAt
lemma isOpen_regAt : IsOpen {x | RegAt k f x} :=
  isOpen_iff_mem_nhds.2 fun _ h => RegAt.eventually h
lemma regAt_const {c : Y} : RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ _ => Plots.const⟩
lemma regAt_id : RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id, fun _ _ _ _ _ _ hp => hp⟩
variable {s t : Set X} {u : Set Y}
namespace RegOn
protected lemma regAt (h : RegOn k f s) (hx : x ∈ s) : RegAt k f x := h hx
protected lemma continuousOn (h : RegOn k f s) : ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt
protected lemma mono (h : RegOn k f s) (ht : t ⊆ s) : RegOn k f t := fun _ hx => h (ht hx)
protected lemma of_le (h : RegOn k f s) (le : l ≤ k) : RegOn l f s :=
  fun _ hx => (h hx).mono le
protected lemma smoothOn (h : RegOn k f s) : SmoothOn f s := h.of_le (Reg.smooth_le k)
lemma congr' (h : RegOn k f s) (he : ∀ x ∈ s, f =ᶠ[𝓝 x] f') : RegOn k f' s :=
  fun _ hx => (h hx).congr (he _ hx)
protected lemma congr (h : RegOn k f s) (hs : IsOpen s) (he : EqOn f f' s) : RegOn k f' s :=
  h.congr' fun _ hx => (hs.eventually_mem hx).mono fun _ hy => he hy
protected lemma comp (hg : RegOn k g u) (hf : RegOn k f s) (hm : MapsTo f s u) :
    RegOn k (g ∘ f) s :=
  fun _ hx => (hg (hm hx)).comp (hf hx)
end RegOn
lemma regOn_const {c : Y} : RegOn k (fun _ => c) s := fun _ _ => regAt_const
lemma regOn_id : RegOn k id s := fun _ _ => regAt_id
section Initial
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (pr : ∀ i, A → T i) (d : I → Set A)
public def Plots.initial : Plots A where
  PlotAt k _ p t :=
    ∀ᶠ b in 𝓝 t, ContinuousAt p b ∧ ∀ i, p b ∈ d i → PlotAt k (pr i ∘ p) b
  congr h he := by
    filter_upwards [h, he, eventually_eventually_nhds.mpr he] with b hb he' he''
    refine ⟨hb.1.congr he'', fun i hi => ?_⟩
    rw [← he'] at hi
    exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
  eventually := eventually_eventually_nhds.mpr
  continuousAt h := (Eventually.self_of_nhds h).1
  const := Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ => Plots.const⟩
  mono h le := h.mono fun _ hb => ⟨hb.1, fun i hi => (hb.2 i hi).mono le⟩
  precomp hp hg := by
    filter_upwards [hg.continuousAt.tendsto.eventually hp, hg.eventually] with b hb hg'
    exact ⟨hb.1.comp hg'.continuousAt, fun i hi => (hb.2 i hi).precomp hg'⟩
lemma regOn_initial (i : I) (hd : IsOpen (d i)) (hc : ContinuousOn (pr i) (d i)) :
    letI := Plots.initial pr d
    RegOn k (pr i) (d i) := by
  intro a ha
  filter_upwards [hd.eventually_mem ha] with b hb
  refine ⟨hc.continuousAt (hd.mem_nhds hb), ?_⟩
  rintro l _ _ _ _ rfl hp
  exact (Eventually.self_of_nhds hp).2 i hb
lemma regAt_initial {h : X → A}
    (hreg : ∀ᶠ y in 𝓝 x, ContinuousAt h y ∧
      ∀ i, h y ∈ d i → RegAt k (pr i ∘ h) y) :
    letI := Plots.initial pr d
    RegAt k h x := by
  filter_upwards [hreg, eventually_eventually_nhds.mpr hreg] with y hy hy'
  refine ⟨hy.1, ?_⟩
  rintro l le _ p t rfl hp
  filter_upwards [hp.continuousAt.tendsto.eventually hy', hp.eventually] with b hb hp'
  exact ⟨hb.1.comp hp'.continuousAt, fun i hi => (hb.2 i hi).comp_plot_of_le le hp'⟩
end Initial
section Induced
variable {A : Type*} [TopologicalSpace A] (j : A → Y)
public def Plots.induced : Plots A :=
  Plots.initial (fun _ : Unit => j) (fun _ => univ)
lemma regAt_induced (hj : Continuous j) {a : A} :
    letI := Plots.induced j
    RegAt k j a :=
  regOn_initial (k := k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)
lemma regAt_induced_of_comp {h : X → A} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y)
    (hreg : RegAt k (j ∘ h) x) :
    letI := Plots.induced j
    RegAt k h x :=
  regAt_initial (fun _ : Unit => j) (fun _ => univ)
    ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1, fun _ _ => hy.2⟩)
lemma regAt_induced_iff (hj : IsInducing j) {h : X → A} :
    letI := Plots.induced j
    RegAt k h x ↔ RegAt k (j ∘ h) x := by
  let := Plots.induced j
  refine ⟨fun hh => (regAt_induced j hj.continuous).comp hh, fun hh =>
    regAt_induced_of_comp j ?_ hh⟩
  exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt
end Induced
section Subtype
public instance {p : X → Prop} : Plots (Subtype p) :=
  Plots.induced Subtype.val
lemma regAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x : Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t := {y | p y}))
lemma regAt_subtype_val {p : X → Prop} {x : Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val
lemma RegAt.subtype_val {p : Y → Prop} {h : X → Subtype p} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : Y)) x := regAt_subtype.mp hh
lemma RegAt.subtype_mk {p : Y → Prop} (hf : RegAt k f x) (hp : ∀ x, p (f x)) :
    RegAt k (fun x => (⟨f x, hp x⟩ : Subtype p)) x :=
  regAt_subtype.mpr hf
lemma RegAt.restrict (hf : RegAt k f x) (hx : x ∈ s) :
    RegAt k (s.domRestrict f) ⟨x, hx⟩ :=
  hf.comp (f := Subtype.val) regAt_subtype_val
end Subtype
public instance : Plots (X × Y) where
  PlotAt k _ p t := PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t
  congr h he := ⟨h.1.congr (he.fun_comp _), h.2.congr (he.fun_comp _)⟩
  eventually h := h.1.eventually.and h.2.eventually
  continuousAt h := h.1.continuousAt.prodMk_nhds h.2.continuousAt
  mono h le := ⟨h.1.mono le, h.2.mono le⟩
  precomp hp hg := ⟨hp.1.precomp hg, hp.2.precomp hg⟩
  const := ⟨Plots.const, Plots.const⟩
lemma plotAt_prod {n : ℕ} {p : Cn n → X × Y} {t : Cn n} :
    PlotAt k p t ↔ PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t := Iff.rfl
lemma regAt_fst {xy : X × Y} : RegAt k Prod.fst xy :=
  Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt, fun _ _ _ _ _ _ hp => hp.1⟩
lemma regAt_snd {xy : X × Y} : RegAt k Prod.snd xy :=
  Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt, fun _ _ _ _ _ _ hp => hp.2⟩
lemma RegAt.fst {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).1) x :=
  regAt_fst.comp hh
lemma RegAt.snd {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).2) x :=
  regAt_snd.comp hh
lemma RegAt.prodMk {h : X → Z} (hf : RegAt k f x) (hh : RegAt k h x) :
    RegAt k (fun x => (f x, h x)) x := by
  filter_upwards [hf, hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1, fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp, hh'.2 le he hp⟩⟩
lemma regAt_prod {h : X → Y × Z} :
    RegAt k h x ↔ RegAt k (fun x => (h x).1) x ∧ RegAt k (fun x => (h x).2) x :=
  ⟨fun hh => ⟨hh.fst, hh.snd⟩, fun hh => hh.1.prodMk hh.2⟩
section Pi
variable {I : Type*} {T : I → Type*} [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  {h : X → ∀ i, T i}
public instance : Plots (∀ i, T i) :=
  Plots.initial (fun i h => h i) (fun _ => univ)
lemma regAt_apply (i : I) {a : ∀ i, T i} : RegAt k (fun u => u i) a :=
  regOn_initial (k := k) (fun i (h : ∀ i, T i) => h i) (fun _ => univ) i isOpen_univ
    (continuous_apply i).continuousOn (mem_univ a)
lemma RegAt.apply (hh : RegAt k h x) (i : I) : RegAt k (fun x => h x i) x :=
  (regAt_apply i).comp hh
lemma regAt_pi' :
    RegAt k h x ↔ ∀ᶠ y in 𝓝 x, ∀ i, RegAt k (fun x => h x i) y :=
  ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
    fun hh => regAt_initial (fun i (h : ∀ i, T i) => h i) (fun _ => univ)
      (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt, fun i _ => hy i⟩)⟩
lemma regAt_pi [Finite I] :
    RegAt k h x ↔ ∀ i, RegAt k (fun x => h x i) x :=
  ⟨fun hh => hh.apply,
    fun hh => regAt_pi'.mpr (eventually_all.mpr fun i => (hh i).eventually)⟩
lemma RegAt.pi [Finite I] (hh : ∀ i, RegAt k (fun x => h x i) x) :
    RegAt k (fun x i => h x i) x :=
  regAt_pi.mpr hh
lemma plotAt_pi [Finite I] {n : ℕ} {p : Cn n → ∀ i, T i} {t : Cn n} :
    PlotAt k p t ↔ ∀ i, PlotAt k (fun t => p t i) t := by
  refine ⟨fun hp i => (regAt_apply i).comp_plot hp, fun hp => ?_⟩
  have he : ∀ᶠ b in 𝓝 t, ∀ i, PlotAt k (fun t => p t i) b :=
    eventually_all.mpr fun i => (hp i).eventually
  exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt), fun i _ => hb i⟩
end Pi
public class IsSmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] : Prop where
  plotAt_smooth {n : ℕ} {f : Cn n → E} {x : Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x
public class IsHolModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] : Prop extends IsSmoothModel E where
  plotAt_hol {n : ℕ} {f : Cn n → E} {x : Cn n} : PlotAt .hol f x ↔ AnalyticAt ℂ f x
export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)
section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
public def Plots.ofReal : Plots E where
  PlotAt _ := SmoothNear
  congr := SmoothNear.congr
  eventually := SmoothNear.eventually
  continuousAt := SmoothNear.continuousAt
  const := .of_contDiff contDiff_const
  mono h _ := h
  precomp h hg := h.comp hg.smoothNear
public instance : @IsSmoothModel E _ _ (Plots.ofReal E) := by
  let := Plots.ofReal E
  exact { plotAt_smooth := .rfl }
variable [NormedSpace ℂ E] [CompleteSpace E]
public def Plots.ofComplex : Plots E where
  PlotAt k := ModelRegAt k
  congr := ModelRegAt.congr
  eventually := ModelRegAt.eventually
  continuousAt := ModelRegAt.continuousAt
  const := .const
  mono := ModelRegAt.mono
  precomp := ModelRegAt.comp
public instance isHolModel_ofComplex : @IsHolModel E _ _ _ (Plots.ofComplex E) := by
  let := Plots.ofComplex E
  exact { plotAt_smooth := .rfl, plotAt_hol := .rfl }
end
public instance : Plots ℂ := Plots.ofComplex ℂ
public instance : IsHolModel ℂ := isHolModel_ofComplex ℂ
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n : ℕ} {p : Cn n → E} {t : Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t := by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol
public instance [IsSmoothModel E] [IsSmoothModel F] : IsSmoothModel (E × F) where
  plotAt_smooth := by
    intros
    rw [plotAt_prod, plotAt_smooth, plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst, Eventually.mono h fun _ hb => hb.snd⟩
public instance [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
    IsHolModel (E × F) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intros
    rw [plotAt_prod, plotAt_hol, plotAt_hol]
    exact ⟨fun h => h.1.prod h.2, fun h =>
      ⟨analyticAt_fst.comp h, analyticAt_snd.comp h⟩⟩
section
variable {I : Type*} [Fintype I] {T : I → Type*}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)] [∀ i, Plots (T i)]
public instance [∀ i, IsSmoothModel (T i)] : IsSmoothModel (∀ i, T i) where
  plotAt_smooth := by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth, SmoothNear, contDiffAt_pi, eventually_all]
public instance [∀ i, NormedSpace ℂ (T i)] [∀ i, IsHolModel (T i)] :
    IsHolModel (∀ i, T i) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intro n p t
    rw [plotAt_pi]
    simp only [plotAt_hol]
    exact (analyticAt_pi_iff (f := fun i t => p t i)).symm
end
lemma regAt_cn {n : ℕ} {p : Cn n → X} {t : Cn n} :
    RegAt k p t ↔ PlotAt k p t := by
  constructor
  · intro h
    have hid : PlotAt k id t := plotAt_model.mpr .id
    exact h.comp_plot (p := id) hid
  · intro hp
    filter_upwards [hp.eventually] with b hb
    refine ⟨hb.continuousAt, ?_⟩
    rintro l le _ _ _ rfl hq
    exact (hb.mono le).precomp (plotAt_model.mp hq)
alias ⟨RegAt.plotAt, Plots.PlotAt.regAt⟩ := regAt_cn
public instance : Plots ℝ := Plots.induced Complex.ofReal
lemma regAt_ofReal_iff {h : X → ℝ} :
    RegAt k (fun x => (h x : ℂ)) x ↔ RegAt k h x :=
  (regAt_induced_iff _ Complex.isometry_ofReal.isEmbedding.isInducing).symm
lemma RegAt.ofReal {h : X → ℝ} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : ℂ)) x := regAt_ofReal_iff.mpr hh
public instance : IsSmoothModel ℝ where
  plotAt_smooth := by
    intro n p t
    rw [← regAt_cn, ← regAt_ofReal_iff, regAt_cn, plotAt_smooth]
    exact ⟨fun h => (SmoothNear.of_contDiff Complex.reCLM.contDiff).comp h,
      fun h => (SmoothNear.of_contDiff Complex.ofRealCLM.contDiff).comp h⟩
lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : SmoothNear f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))
lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : ContDiff ℝ ∞ f) : SmoothAt f x :=
  (SmoothNear.of_contDiff h).smoothAt
section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f : E → F} {x : E}
lemma ModelRegAt.regAt (h : ModelRegAt k f x) : RegAt k f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))
lemma holAt_of_analyticAt (h : AnalyticAt ℂ f x) : HolAt f x :=
  ModelRegAt.regAt h
end
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Models ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
variable {k : Reg}
public structure CnSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  inc : E →L[ℝ] Cn n
  proj : Cn n →L[ℝ] E
  proj_inc (x : E) : proj (inc x) = x
@[simp] theorem _mtSimp_74.{_w0} : ∀ {E : Type _w0} [inst : NormedAddCommGroup.{_w0} E] [inst_1 : NormedSpace.{0, _w0} ℝ E] (self : OAI.NumberTheory.Transcendence.Analytic.CnSplit.{_w0} E) (x : E), Eq.{_w0 + 1} ((OAI.NumberTheory.Transcendence.Analytic.CnSplit.proj.{_w0} self) ((OAI.NumberTheory.Transcendence.Analytic.CnSplit.inc.{_w0} self) x)) x := @_root_.OAI.NumberTheory.Transcendence.Analytic.CnSplit.proj_inc.{_w0}
public def CnSplit.ofFiniteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CnSplit E :=
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let i : (Fin n → ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let p : Cn n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
  ⟨n, i.comp e.toContinuousLinearMap, e.symm.toContinuousLinearMap.comp p, e.symm_apply_apply⟩
section Model
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}
section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]
lemma smoothAt_clm (L : E →L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
lemma smoothAt_cle (L : E ≃L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
variable [FiniteDimensional ℝ E]
lemma RegAt.smoothNear (hf : RegAt k f x) : SmoothNear f x := by
  let S := CnSplit.ofFiniteDimensional E
  have h : SmoothNear (f ∘ S.proj) (S.inc x) :=
    plotAt_smooth.mp (((S.proj_inc x).symm ▸ hf.smoothAt : SmoothAt f (S.proj (S.inc x))).comp
      (smoothAt_clm S.proj)).plotAt
  refine (h.comp (.of_contDiff S.inc.contDiff)).congr (Eventually.of_forall fun y => ?_)
  exact congrArg f (S.proj_inc y)
lemma RegAt.contDiffAt (hf : RegAt k f x) : ContDiffAt ℝ ∞ f x :=
  hf.smoothNear.contDiffAt
lemma RegAt.differentiableAt (hf : RegAt k f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)
lemma smoothAt_iff : SmoothAt f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
  ⟨RegAt.smoothNear, SmoothNear.smoothAt⟩
lemma RegOn.contDiffOn {s : Set E} (hf : RegOn k f s) : ContDiffOn ℝ ∞ f s :=
  fun _ hx => (hf hx).contDiffAt.contDiffWithinAt
lemma smoothOn_iff {s : Set E} (hs : IsOpen s) :
    SmoothOn f s ↔ ContDiffOn ℝ ∞ f s :=
  ⟨RegOn.contDiffOn, fun hf _ hx => smoothAt_iff.mpr <|
    (hs.eventually_mem hx).mono fun _ hy => hf.contDiffAt (hs.mem_nhds hy)⟩
lemma forall_smoothAt : (∀ x, SmoothAt f x) ↔ ContDiff ℝ ∞ f := by
  rw [← contDiffOn_univ, ← smoothOn_iff isOpen_univ]
  exact ⟨fun h _ _ => h _, fun h _ => h (mem_univ _)⟩
end Smooth
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
lemma holAt_of_smooth_analytic (hs : SmoothAt f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : HolAt f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))
lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt
lemma regAt_clm (L : E →L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
variable [FiniteDimensional ℂ E]
lemma RegAt.analyticAt (hf : HolAt f x) : AnalyticAt ℂ f x := by
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hf' : HolAt f (e.symm (e x)) := by simpa using hf
  have h : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    plotAt_hol.mp (hf'.comp (regAt_cle _)).plotAt
  exact (h.comp (e.analyticAt x)).congr
    (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))
lemma RegOn.analyticOnNhd {s : Set E} (hf : HolOn f s) : AnalyticOnNhd ℂ f s :=
  fun _ hx => (hf hx).analyticAt
variable [CompleteSpace F]
lemma holAt_iff : HolAt f x ↔ AnalyticAt ℂ f x :=
  ⟨RegAt.analyticAt, holAt_of_analyticAt⟩
lemma holOn_iff {s : Set E} : HolOn f s ↔ AnalyticOnNhd ℂ f s :=
  ⟨RegOn.analyticOnNhd, fun hf _ hx => holAt_iff.mpr (hf _ hx)⟩
end Model
public class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y
public class RegNeg (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Neg Y] : Prop where
  regAt_neg {y : Y} : RegAt k Neg.neg y
public class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y
public class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y
public class RegSMul (k : Reg) (R Y : Type*) [TopologicalSpace R] [Plots R]
    [TopologicalSpace Y] [Plots Y] [SMul R Y] : Prop where
  regAt_smul {y : R × Y} : RegAt k (fun z => z.1 • z.2) y
variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}
namespace RegAt
variable {f g : X → Y}
protected lemma add [Add Y] [RegAdd k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)
protected lemma neg [Neg Y] [RegNeg k Y] (hf : RegAt k f x) :
    RegAt k (fun x => - f x) x :=
  RegNeg.regAt_neg.comp hf
protected lemma sub [AddGroup Y] [RegAdd k Y] [RegNeg k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
protected lemma mul [Mul Y] [RegMul k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)
protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf : RegAt k f x) (h : f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf
protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) (h : g x ≠ 0) :
    RegAt k (fun x => f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)
protected lemma pow [Monoid Y] [RegMul k Y] (hf : RegAt k f x) (n : ℕ) :
    RegAt k (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
protected lemma smul {R : Type*} [TopologicalSpace R] [Plots R] [SMul R Y] [RegSMul k R Y]
    {c : X → R} (hc : RegAt k c x) (hf : RegAt k f x) :
    RegAt k (fun x => c x • f x) x :=
  RegSMul.regAt_smul.comp (hc.prodMk hf)
protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
end RegAt
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]
section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]
public instance : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd
public instance : RegNeg k E where
  regAt_neg := regAt_of_entire contDiff_id.neg fun _ => analyticAt_id.neg
public instance : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E] : RegSMul k A E where
  regAt_smul := regAt_of_entire (contDiff_fst.smul contDiff_snd)
    fun _ => analyticAt_fst.smul analyticAt_snd
end Complex
variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]
public instance : RegAdd .smooth E where
  regAt_add := smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)
public instance : RegNeg .smooth E where
  regAt_neg := smoothAt_of_contDiff contDiff_id.neg
public instance : RegMul .smooth A where
  regAt_mul := smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] : RegSMul .smooth A E where
  regAt_smul := smoothAt_of_contDiff (contDiff_fst.smul contDiff_snd)
end
public instance : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt
public instance : RegAdd k ℝ where
  regAt_add := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_add]
    exact regAt_fst.ofReal.add regAt_snd.ofReal
public instance : RegNeg k ℝ where
  regAt_neg := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_neg]
    exact regAt_id.ofReal.neg
public instance : RegMul k ℝ where
  regAt_mul := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_mul]
    exact regAt_fst.ofReal.mul regAt_snd.ofReal
public instance : RegInv₀ k ℝ where
  regAt_inv h := by
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_inv]
    exact regAt_id.ofReal.inv (Complex.ofReal_ne_zero.mpr h)
public instance : RegSMul k ℝ ℝ where
  regAt_smul := RegMul.regAt_mul
public instance (priority := 900) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E] : RegSMul k ℝ E where
  regAt_smul := by
    intro y
    have h : RegAt k (fun z : ℝ × E => (z.1 : ℂ) • z.2) y := regAt_fst.ofReal.smul regAt_snd
    exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)
lemma RegAt.re {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).re) x :=
  (smoothAt_clm Complex.reCLM).comp hf
lemma RegAt.im {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).im) x :=
  (smoothAt_clm Complex.imCLM).comp hf
lemma RegAt.conj {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.AffineSol ===
section
section
namespace OAI.NumberTheory.Transcendence
variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]
public structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r
namespace Sol
variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
public instance : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl
public instance : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom
@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r
theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]
theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl
@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl
public def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩
@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl
public def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl
@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl
public def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩
@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl
public def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩
@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl
public def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩
@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl
section Topology
open Topology
variable [TopologicalSpace L]
public instance : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance
theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩
public instance [T2Space L] : T2Space (Sol ι A) := isEmbedding.t2Space
theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous
theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff
theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _
end Topology
open TensorProduct
section Tensor
variable [Algebra R S] {σ : S →+* L}
public def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight
@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl
public noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)
@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a
public noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    apply Sol.ext; intro v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by apply Sol.ext; intro a; simp
public noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv := tensorEquiv
  continuous_toFun := (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun := by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | zero => simp only [map_zero]; exact continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)
end Tensor
end Sol
end OAI.NumberTheory.Transcendence
theorem _root_.OAI.NumberTheory.Transcendence.Sol.ext_iff.{_w0,_w1,_w2} : ∀ {R : Type _w0} {L : Type _w1} [inst : CommRing.{_w0} R] [inst_1 : CommRing.{_w1} L] {ι : RingHom.{_w0, _w1} R L} {A : Type _w2} [inst_2 : CommRing.{_w2} A] [inst_3 : Algebra.{_w0, _w2} R A] {x y : OAI.NumberTheory.Transcendence.Sol.{_w0, _w1, _w2} ι A}, Eq.{max (_w1 + 1) (_w2 + 1)} x y ↔ ∀ (a : A), Eq.{_w1 + 1} (x a) (y a) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Sol.ext; exact _h⟩
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Sol ===
section
section
noncomputable section
open Topology Filter OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]
  {ι : R →+* ℂ}
  {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {k : Reg}
public instance : Plots (Sol ι A) :=
  Plots.induced (fun y => (y : A → ℂ))
theorem regAt_coe_iff {f : X → Sol ι A} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => (f x : A → ℂ)) x ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k f x :=
  (regAt_induced_iff _ isEmbedding.isInducing).symm
theorem regAt_iff {f : X → Sol ι A} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k f x ↔ ∀ᶠ y in 𝓝 x, ∀ a : A, OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => f x a) y :=
  regAt_coe_iff.symm.trans regAt_pi'
theorem regOn_iff {f : X → Sol ι A} {s : Set X} (hs : IsOpen s) :
    RegOn k f s ↔ ∀ a : A, RegOn k (fun x => f x a) s :=
  ⟨fun h a _ hx => (regAt_iff.mp (h hx)).self_of_nhds a,
   fun h _ hx => regAt_iff.mpr <| (hs.eventually_mem hx).mono fun _ hy a => h a hy⟩
theorem regAt_apply (p : Sol ι A) (a : A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y a) p :=
  (regAt_coe_iff.mpr regAt_id).apply a
theorem regAt_comp (p : Sol ι B) (f : A →ₐ[R] B) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.comp f) p :=
  regAt_iff.mpr <| Eventually.of_forall fun _ a => regAt_apply _ (f a)
end OAI.NumberTheory.Transcendence.Sol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.AlgebraDefs ===
section
section
noncomputable section
open KaehlerDifferential
namespace OAI.NumberTheory.Transcendence.Curves
public class SmoothCurve (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop
    extends Algebra.Smooth k A where
  rankAtStalk : Module.rankAtStalk (R := A) Ω[A⁄k] = 1
public abbrev HdR (k A : Type*) [Field k] [CommRing A] [Algebra k A] :=
  Ω[A⁄k] ⧸ LinearMap.range (D k A).toLinearMap
public abbrev classOf (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Ω[A⁄k] →ₗ[k] HdR k A :=
  Submodule.mkQ _
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.OneForm ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Set Topology Filter Analytic
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D] [Plots C] [Plots D]
  {p q : ℂ → C} {z : ℂ}
public structure FormLaws (v : (ℂ → C) → ℂ → ℂ) : Prop where
  analytic {p : ℂ → C} {z : ℂ} : HolAt p z → AnalyticAt ℂ (v p) z
  congr {p q : ℂ → C} {z : ℂ} : HolAt p z → p =ᶠ[𝓝 z] q → v p z = v q z
  comp {p : ℂ → C} {f : ℂ → ℂ} {z : ℂ} :
    HolAt p (f z) → AnalyticAt ℂ f z →
    v (p ∘ f) z = v p (f z) * deriv f z
variable (C) in
public def formSubmodule : Submodule ℂ ((ℂ → C) → ℂ → ℂ) where
  carrier := {v | FormLaws v ∧ ∀ ⦃p z⦄, ¬ HolAt p z → v p z = 0}
  zero_mem' :=
    ⟨⟨fun _ => analyticAt_const, fun _ _ => rfl, fun _ _ => by simp⟩, fun _ _ _ => rfl⟩
  add_mem' {v w} h k :=
    ⟨⟨fun hp => (h.1.analytic hp).add (k.1.analytic hp),
      fun hp e => congrArg₂ (· + ·) (h.1.congr hp e) (k.1.congr hp e),
      fun hp hf => by simp only [Pi.add_apply, h.1.comp hp hf, k.1.comp hp hf, add_mul]⟩,
      fun _ _ hp => by simp only [Pi.add_apply, h.2 hp, k.2 hp, add_zero]⟩
  smul_mem' c _ h :=
    ⟨⟨fun hp => analyticAt_const.mul (h.1.analytic hp),
      fun hp e => congrArg (c * ·) (h.1.congr hp e),
      fun hp hf => by simp only [Pi.smul_apply, h.1.comp hp hf, smul_eq_mul, mul_assoc]⟩,
      fun _ _ hp => by simp only [Pi.smul_apply, h.2 hp, smul_zero]⟩
public def OneForm (C : Type*) [TopologicalSpace C] [Plots C] : Type _ := formSubmodule C
deriving AddCommGroup, Module ℂ
namespace OneForm
public def eval (ω : OneForm C) : (ℂ → C) → ℂ → ℂ := ω.1
variable (ω η : OneForm C)
theorem laws : FormLaws ω.eval := ω.2.1
theorem analytic (hp : HolAt p z) : AnalyticAt ℂ (ω.eval p) z :=
  ω.laws.analytic hp
theorem congr (hp : HolAt p z) (e : p =ᶠ[𝓝 z] q) :
    ω.eval p z = ω.eval q z := ω.laws.congr hp e
theorem comp {f : ℂ → ℂ} (hp : HolAt p (f z)) (hf : AnalyticAt ℂ f z) :
    ω.eval (p ∘ f) z = ω.eval p (f z) * deriv f z :=
  ω.laws.comp hp hf
theorem eval_zero_of_not (hp : ¬ HolAt p z) : ω.eval p z = 0 := ω.2.2 hp
theorem ext (h : ∀ p z, HolAt p z → ω.eval p z = η.eval p z) : ω = η := by
  apply Subtype.ext
  funext p z
  change ω.eval p z = η.eval p z
  by_cases hp : HolAt p z
  · exact h p z hp
  · rw [ω.eval_zero_of_not hp, η.eval_zero_of_not hp]
@[simp] theorem zero_eval : (0 : OneForm C).eval p z = 0 := rfl
@[simp] theorem add_eval : (ω + η).eval p z = ω.eval p z + η.eval p z := rfl
@[simp] theorem neg_eval : (-ω).eval p z = -ω.eval p z := rfl
@[simp] theorem smul_eval (c : ℂ) : (c • ω).eval p z = c * ω.eval p z := rfl
@[simp] theorem sub_eval : (ω - η).eval p z = ω.eval p z - η.eval p z := rfl
public def evalₗ (p : ℂ → C) (z : ℂ) : OneForm C →ₗ[ℂ] ℂ where
  toFun ω := ω.eval p z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem evalₗ_apply : evalₗ p z ω = ω.eval p z := rfl
open Classical in
public def ofLaws (v : (ℂ → C) → ℂ → ℂ) (h : FormLaws v) : OneForm C :=
  ⟨fun p z => if HolAt p z then v p z else 0, ⟨{
    analytic := fun hp => (h.analytic hp).congr (hp.eventually.mono fun _ h' => (if_pos h').symm)
    congr := fun hp e => by rw [if_pos hp, if_pos (hp.congr e), h.congr hp e]
    comp := fun hp hf => by
      rw [if_pos (hp.comp (holAt_of_analyticAt hf)), if_pos hp, h.comp hp hf]
  }, fun _ _ hp => if_neg hp⟩⟩
theorem ofLaws_eval (v : (ℂ → C) → ℂ → ℂ) (h : FormLaws v) (hp : HolAt p z) :
    (ofLaws v h).eval p z = v p z := by
  classical
  exact if_pos hp
section
variable (f : C → ℂ) (hf : ∀ x, HolAt f x)
public def d (hf : ∀ x, HolAt f x) : OneForm C :=
  ofLaws (fun p => deriv (f ∘ p)) {
    analytic := fun hp => ((hf _).comp hp).analyticAt.deriv
    congr := fun _ e => (e.fun_comp f).deriv_eq
    comp := fun {_ _ z} hp hg =>
      deriv_comp z ((hf _).comp hp).analyticAt.differentiableAt hg.differentiableAt
  }
theorem d_eval (hp : HolAt p z) : (d f hf).eval p z = deriv (f ∘ p) z :=
  ofLaws_eval _ _ hp
public def mul (f : C → ℂ) (hf : ∀ x, HolAt f x) (ω : OneForm C) : OneForm C :=
  ofLaws (fun p z => f (p z) * ω.eval p z) {
    analytic := fun hp => ((hf _).comp hp).analyticAt.mul (ω.analytic hp)
    congr := fun hp e => by rw [ω.congr hp e, e.self_of_nhds]
    comp := fun hp hg => by rw [ω.comp hp hg, mul_assoc]; rfl
  }
@[simp] theorem mul_eval : (mul f hf ω).eval p z = f (p z) * ω.eval p z := by
  by_cases hp : HolAt p z
  · exact ofLaws_eval _ _ hp
  · rw [eval_zero_of_not _ hp, eval_zero_of_not _ hp, mul_zero]
public def ofFun (f g : C → ℂ) (hf : ∀ x, HolAt f x) (hg : ∀ x, HolAt g x) : OneForm C :=
  mul f hf (d g hg)
end
public def pull (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) : OneForm C :=
  ofLaws (fun p => ω.eval (f ∘ p)) {
    analytic := fun hp => ω.analytic ((hf _).comp hp)
    congr := fun hp e => ω.congr ((hf _).comp hp) (e.fun_comp _)
    comp := fun hp hg => ω.comp ((hf _).comp hp) hg
  }
theorem pull_eval (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) (hp : HolAt p z) :
    (pull f hf ω).eval p z = ω.eval (f ∘ p) z :=
  ofLaws_eval _ _ hp
end OneForm
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
open OneForm Analytic KaehlerDifferential
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (ι : k →+* ℂ)
theorem analytic_eval {ι : k →+* ℂ} {p : ℂ → Sol ι A} {z} (hp : HolAt p z) (a : A) :
    AnalyticAt ℂ (fun t => p t a) z :=
  ((Sol.regAt_apply _ a).comp hp).analyticAt
section
local instance : Module k (OneForm (Sol ι A)) := Module.compHom _ ι
local instance : SMul A (OneForm (Sol ι A)) :=
  ⟨fun a => OneForm.mul _ (fun x => x.regAt_apply a)⟩
private theorem eval_smul_left (a : A) (ω : OneForm (Sol ι A)) (p z) :
    (a • ω).eval p z = p z a * ω.eval p z :=
  mul_eval ..
local instance : Module A (OneForm (Sol ι A)) where
  one_smul _ := by apply OneForm.ext; intro p z hp; simp [eval_smul_left]
  mul_smul _ _ _ := by apply OneForm.ext; intro p z hp; simp [eval_smul_left, mul_assoc]
  add_smul _ _ _ := by apply OneForm.ext; intro p z hp; simp [eval_smul_left, add_mul]
  zero_smul _ := by apply OneForm.ext; intro p z hp; simp [eval_smul_left]
  smul_add _ _ _ := by apply OneForm.ext; intro p z hp; simp [eval_smul_left, mul_add]
  smul_zero _ := by apply OneForm.ext; intro p z hp; simp [eval_smul_left]
local instance : IsScalarTower k A (OneForm (Sol ι A)) :=
  .of_algebraMap_smul fun r ω => by
    change _ = ι r • ω
    apply OneForm.ext; intro p z hp
    simp [eval_smul_left]
public def oneFormDerivation : Derivation k A (OneForm (Sol ι A)) where
  toFun a := d _ (fun x => x.regAt_apply a)
  map_add' a b := by
    apply OneForm.ext; intro p z hp
    simp only [add_eval, d_eval _ _ hp, Function.comp_def, map_add]
    exact deriv_fun_add (analytic_eval hp a).differentiableAt (analytic_eval hp b).differentiableAt
  map_smul' r a := by
    change _ = ι r • d _ _
    apply OneForm.ext; intro p z hp
    simp only [smul_eval, d_eval _ _ hp, Function.comp_def, Sol.map_smul]
    exact deriv_const_mul _ (analytic_eval hp a).differentiableAt
  map_one_eq_zero' := by
    apply OneForm.ext; intro p z hp
    simp [d_eval _ _ hp, Function.comp_def]
  leibniz' a b := by
    apply OneForm.ext; intro p z hp
    simp only [add_eval, LinearMap.coe_mk, AddHom.coe_mk, eval_smul_left, d_eval _ _ hp,
      Function.comp_def, map_mul]
    rw [deriv_fun_mul (analytic_eval hp a).differentiableAt (analytic_eval hp b).differentiableAt,
      add_comm, mul_comm _ (p z b)]
public def oneForm : Ω[A⁄k] →ₛₗ[ι] OneForm (Sol ι A) where
  toFun := (oneFormDerivation ι).liftKaehlerDifferential
  map_add' := map_add _
  map_smul' r := ((oneFormDerivation ι).liftKaehlerDifferential.restrictScalars k).map_smul r
theorem oneForm_D (a : A) :
    oneForm ι (D k A a) = d _ (fun x => x.regAt_apply a) :=
  (oneFormDerivation ι).liftKaehlerDifferential_comp_D a
theorem oneForm_smul (a : A) (ω : Ω[A⁄k]) :
    oneForm ι (a • ω) = OneForm.mul _ (fun x => x.regAt_apply a) (oneForm ι ω) :=
  (oneFormDerivation ι).liftKaehlerDifferential.map_smul a ω
end
theorem oneForm_eval_D {p : ℂ → Sol ι A} {z : ℂ} (hp : HolAt p z) (a : A) :
    (oneForm ι (D k A a)).eval p z = deriv (fun t => p t a) z := by
  rw [oneForm_D, d_eval _ _ hp]
  rfl
theorem oneForm_eval_smul (a : A) (ω : Ω[A⁄k]) (p z) :
    (oneForm ι (a • ω)).eval p z = p z a * (oneForm ι ω).eval p z := by
  rw [oneForm_smul, OneForm.mul_eval]
theorem differential_induction {motive : Ω[A⁄k] → Prop}
    (d : ∀ a, motive (D k A a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (a : A) b, motive b → motive (a • b)) (ω : Ω[A⁄k]) :
    motive ω := by
  have h : ω ∈ Submodule.span A (Set.range (D k A)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact d a
  | zero => simpa using d 0
  | add _ _ _ _ h₁ h₂ => exact add _ _ h₁ h₂
  | smul _ _ _ h => exact smul _ _ h
theorem oneForm_map {L B : Type*} [CommRing L] [CommRing B]
    [Algebra L B] [Algebra A B] [Algebra k L] [Algebra k B]
    [IsScalarTower k A B] [IsScalarTower k L B] [SMulCommClass L A B]
    (κ : L →+* ℂ)
    (f : Sol κ B → Sol ι A) (hf : ∀ x, HolAt f x)
    (hf' : ∀ x a, f x a = x (algebraMap A B a)) (ω : Ω[A⁄k]) :
    oneForm κ (KaehlerDifferential.map k L A B ω) = pull f hf (oneForm ι ω) := by
  apply OneForm.ext; intro p z hp
  rw [pull_eval _ _ _ hp]
  induction ω using differential_induction with
  | d a =>
    rw [map_D, oneForm_eval_D _ hp, oneForm_eval_D _ ((hf _).comp hp)]
    simp only [Function.comp_apply, hf']
  | add _ _ h₁ h₂ => simp only [map_add, add_eval, h₁, h₂]
  | smul a ω h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul B a, oneForm_eval_smul, oneForm_eval_smul, h]
    simp only [Function.comp_apply, hf']
end OAI.NumberTheory.Transcendence.Curves
theorem _root_.OAI.NumberTheory.Transcendence.Curves.OneForm.ext_iff.{_w0} : ∀ {C : Type _w0} [inst : TopologicalSpace.{_w0} C] [inst_1 : OAI.NumberTheory.Transcendence.Analytic.Plots.{_w0} C] {ω η : OAI.NumberTheory.Transcendence.Curves.OneForm.{_w0} C}, Eq.{_w0 + 1} ω η ↔ ∀ (p : ℂ → C) (z : ℂ), OAI.NumberTheory.Transcendence.Analytic.RegAt.{0, _w0} OAI.NumberTheory.Transcendence.Analytic.Reg.hol p z → Eq.{1} (OAI.NumberTheory.Transcendence.Curves.OneForm.eval.{_w0} ω p z) (OAI.NumberTheory.Transcendence.Curves.OneForm.eval.{_w0} η p z) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.OneForm.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.PathDeriv ===
section
section
noncomputable section
open Set Topology Filter
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  {x y z : C}
public abbrev PathFn (x : C) (A : Type*) := ∀ ⦃y : C⦄, πpath x y → A
variable {A B : Type*} {F : PathFn x A} {g : C → A} {γ : πpath x y}
public def Continues (F : PathFn x A) (γ : πpath x y) (g : C → A) : Prop :=
  ∃ U ∈ 𝓝 y, ∀ ⦃z : C⦄ (p : Path y z), (∀ t, p t ∈ U) → F (γ.trans (.mk p)) = g z
namespace Continues
theorem self (h : Continues F γ g) : g y = F γ := by
  obtain ⟨U, hU, h⟩ := h
  have := (h (Path.refl y) (fun _ => mem_of_mem_nhds hU)).symm
  simpa using this
theorem congr (h : Continues F γ g) {g' : C → A} (e : g =ᶠ[𝓝 y] g') :
    Continues F γ g' := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨_, inter_mem hU e, fun z p hp =>
    (h p (fun t => (hp t).1)).trans ?_⟩
  simpa using (hp 1).2
theorem comp (h : Continues F γ g) (f : A → B) :
    Continues (fun _ δ => f (F δ)) γ (fun x => f (g x)) := by
  obtain ⟨U, hU, h⟩ := h
  exact ⟨U, hU, fun _ p hp => congrArg f (h p hp)⟩
theorem comp₂ {E : Type*} {F' : PathFn x B} {g' : C → B}
    (h : Continues F γ g) (h' : Continues F' γ g') (f : A → B → E) :
    Continues (fun _ δ => f (F δ) (F' δ)) γ (fun x => f (g x) (g' x)) := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨V, hV, h'⟩ := h'
  exact ⟨U ∩ V, inter_mem hU hV, fun _ p hp =>
    congrArg₂ f (h p (fun t => (hp t).1)) (h' p (fun t => (hp t).2))⟩
theorem unique [LocallyPathConnectedSpace C] {g' : C → A}
    (h : Continues F γ g) (h' : Continues F γ g') :
    g =ᶠ[𝓝 y] g' := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨V, hV, h'⟩ := h'
  filter_upwards [pathComponentIn_mem_nhds (inter_mem hU hV)] with z hz
  obtain ⟨p, hp⟩ := hz
  exact (h p (fun t => (hp t).1)).symm.trans (h' p (fun t => (hp t).2))
theorem propagate (h : Continues F γ g) :
    ∃ U ∈ 𝓝 y, ∀ ⦃z⦄ (p : Path y z), (∀ t, p t ∈ U) →
      Continues F (γ.trans (.mk p)) g := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨U, hUV, hU, hy⟩ := mem_nhds_iff.mp hV
  refine ⟨U, hU.mem_nhds hy, fun z p hp =>
    ⟨U, hU.mem_nhds (by simpa using hp 1), fun t q hq => ?_⟩⟩
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
  apply h
  rw [← range_subset_iff, Path.trans_range]
  exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq) |>.trans hUV
theorem exists_eventually [LocallyPathConnectedSpace C] (h : Continues F γ g) :
    ∀ᶠ z in 𝓝 y, ∃ δ : πpath y z, Continues F (γ.trans δ) g := by
  obtain ⟨U, hU, hu⟩ := h.propagate
  filter_upwards [pathComponentIn_mem_nhds hU] with z hz
  obtain ⟨p, hp⟩ := hz
  exact ⟨_, hu p hp⟩
end Continues
section
variable {T : Type*} [TopologicalSpace T] {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
public def BranchAt (p : T → C) (q : ∀ t, πpath x (p t)) (t : T) : Prop :=
  ∀ U ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, ∃ r : Path (p t) (p s),
    (∀ u, r u ∈ U) ∧ q s = (q t).trans (.mk r)
theorem Continues.branch (h : Continues F (q t) g) (hq : BranchAt p q t) :
    ∀ᶠ s in 𝓝 t, F (q s) = g (p s) := by
  obtain ⟨U, hU, hu⟩ := h
  filter_upwards [hq U hU] with s hs
  obtain ⟨r, hr, eq⟩ := hs
  rw [eq, hu r hr]
theorem BranchAt.comp {S : Type*} [TopologicalSpace S] {f : S → T} {s}
    (hq : BranchAt p q (f s)) (hf : ContinuousAt f s) :
    BranchAt (p ∘ f) (fun s => q (f s)) s :=
  fun U hU => hf.tendsto.eventually (hq U hU)
theorem BranchAt.trans (hq : BranchAt p q t) (γ : πpath y x) :
    BranchAt p (fun t => γ.trans (q t)) t := by
  intro U hU
  filter_upwards [hq U hU] with s hs
  obtain ⟨r, hr, e⟩ := hs
  exact ⟨r, hr, by rw [e, Path.Homotopic.Quotient.trans_assoc]⟩
end
open unitInterval
theorem branchAt_subpath (p : Path x y) (a t : I) :
    BranchAt p (fun s => .mk (p.subpath a s)) t := by
  intro U hU
  have hc : Continuous (fun z : I × I => p.subpath t z.1 z.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have h : ∀ᶠ s in 𝓝 t, ∀ u ∈ (univ : Set I), p.subpath t s u ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto (t, u)).eventually (by simpa [Path.subpath_self] using hU)
  filter_upwards [h] with s hs
  refine ⟨p.subpath t s, fun u => hs u trivial, ?_⟩
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩).symm
theorem full_subpath_induction {motive : ∀ {x y : C}, Path x y → Prop}
    (h : ∀ ⦃x y⦄ (p : Path x y), motive (p.subpath 0 1)) (p : Path x y) : motive p := by
  have step : ∀ {a b} (hx : a = x) (hy : b = y), motive (p.cast hx hy) → motive p := by
    rintro _ _ rfl rfl; exact id
  have := h p
  rw [Path.subpath_zero_one] at this
  exact step _ _ this
theorem PathFn.constant
    (h : ∀ ⦃y⦄ (γ : πpath x y), Continues F γ (fun _ => F γ)) :
    F γ = F (.refl x) := by
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    induction p using full_subpath_induction with
    | _ p =>
      have hl : IsLocallyConstant (fun t => F (.mk (p.subpath 0 t))) :=
        (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
          (h _).branch (branchAt_subpath p 0 t)
      simpa [Path.subpath_self] using hl.apply_eq_of_preconnectedSpace 1 0
variable [Plots C]
public def HasPathDerivAt (F : PathFn x ℂ) (γ : πpath x y) (ω : (ℂ → C) → ℂ → ℂ) : Prop :=
  ∃ g, Continues F γ g ∧ ∀ ⦃p z⦄, p z = y → HolAt p z →
    HasDerivAt (fun t => g (p t)) (ω p z) z
namespace HasPathDerivAt
variable {F G : PathFn x ℂ} {ω η : (ℂ → C) → ℂ → ℂ}
protected theorem congr (h : HasPathDerivAt F γ ω)
    (he : ∀ p z, p z = y → HolAt p z → ω p z = η p z) : HasPathDerivAt F γ η := by
  obtain ⟨g, hg, d⟩ := h
  exact ⟨g, hg, fun p z e hp => he p z e hp ▸ d e hp⟩
protected theorem const (γ : πpath x y) (c : ℂ) :
    HasPathDerivAt (fun _ _ => c) γ (fun _ _ => 0) :=
  ⟨fun _ => c, ⟨_, univ_mem, fun _ _ _ => rfl⟩, fun _ _ _ _ => hasDerivAt_const ..⟩
protected theorem add (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ + G δ) γ (fun p z => ω p z + η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  exact ⟨_, hg.comp₂ hf (· + ·), fun _ _ e hp => (dg e hp).add (df e hp)⟩
protected theorem sub (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ - G δ) γ (fun p z => ω p z - η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  exact ⟨_, hg.comp₂ hf (· - ·), fun _ _ e hp => (dg e hp).sub (df e hp)⟩
protected theorem mul (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ * G δ) γ (fun p z => ω p z * G γ + F γ * η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  refine ⟨_, hg.comp₂ hf (· * ·), fun p z e hp => ?_⟩
  simpa only [e, hf.self, hg.self] using! (dg e hp).mul (df e hp)
protected theorem mul_const (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => F δ * c) γ (fun p z => ω p z * c) := by
  simpa using h.mul (.const γ c)
protected theorem const_mul (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => c * F δ) γ (fun p z => c * ω p z) := by
  simpa using (HasPathDerivAt.const γ c).mul h
protected theorem sum {ι : Type*} {F : ι → PathFn x ℂ} {ω : ι → (ℂ → C) → ℂ → ℂ}
    {s : Finset ι} (h : ∀ i ∈ s, HasPathDerivAt (F i) γ (ω i)) :
    HasPathDerivAt (fun _ δ => ∑ i ∈ s, F i δ) γ (fun p z => ∑ i ∈ s, ω i p z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .const ..
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))
theorem deriv [LocallyPathConnectedSpace C] (h : HasPathDerivAt F γ ω)
    {g : C → ℂ} (hg : Continues F γ g)
    {p : ℂ → C} {t} (hp : HolAt p t) (e : p t = y) :
    HasDerivAt (fun u => g (p u)) (ω p t) t := by
  obtain ⟨f, hf, df⟩ := h
  apply (df e hp).congr_of_eventuallyEq
  exact hp.continuousAt.tendsto.eventually (e ▸ hg.unique hf)
theorem branch {p : ℂ → C} {q : ∀ t, πpath x (p t)} {t : ℂ}
    (h : HasPathDerivAt F (q t) ω) (hp : HolAt p t) (hq : BranchAt p q t) :
    HasDerivAt (fun u => F (q u)) (ω p t) t := by
  obtain ⟨g, hg, d⟩ := h
  exact (d rfl hp).congr_of_eventuallyEq (hg.branch hq)
theorem along {δ : πpath y z} (h : HasPathDerivAt F (γ.trans δ) ω) :
    HasPathDerivAt (fun _ p => F (γ.trans p)) δ ω := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  exact ⟨g, ⟨U, hU, fun _ p hp => by
    beta_reduce
    rw [← Path.Homotopic.Quotient.trans_assoc, c p hp]⟩, d⟩
theorem map [Plots D] {f : C(C, D)} {F : PathFn (f x) ℂ} {ω : (ℂ → D) → ℂ → ℂ}
    (h : HasPathDerivAt F (γ.map f) ω) (hf : HolAt f y) :
    HasPathDerivAt (fun _ p => F (p.map f)) γ (fun p => ω (f ∘ p)) := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  refine ⟨g ∘ f, ⟨_, hf.continuousAt hU, fun _ p hp => ?_⟩, ?_⟩
  · beta_reduce
    have eq : (γ.trans (.mk p)).map f =
        (γ.map f).trans (.mk (p.map f.continuous)) := by
      clear c
      induction γ using Path.Homotopic.Quotient.ind with
      | _ _ =>
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
          Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map]
    rw [eq]
    exact c _ hp
  · rintro p t rfl hp
    exact d (p := f ∘ p) rfl (hf.comp hp)
end HasPathDerivAt
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.LocalSolve ===
section
section
noncomputable section
open Set Topology
namespace OAI.NumberTheory.Transcendence.Curves
namespace LocalSolve
variable {X : Type*} {S : X → Type*}
public structure IsDomain (ok : (∀ x, S x) → X → Prop) (U : Set X) : Prop where
  existence : ∀ x ∈ U, ∀ s : S x, ∃ f, (∀ y ∈ U, ok f y) ∧ f x = s
  uniqueness : ∀ {f g}, (∀ y ∈ U, ok f y) → (∀ y ∈ U, ok g y) →
    ∀ x ∈ U, f x = g x → ∀ y ∈ U, f y = g y
end LocalSolve
public structure LocalSolve (X : Type*) [TopologicalSpace X] (S : X → Type*) where
  ok : (∀ x, S x) → X → Prop
  domains : ∀ x U, IsOpen U → x ∈ U →
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ LocalSolve.IsDomain ok V
namespace LocalSolve
variable {X : Type*} [TopologicalSpace X] {S : X → Type*}
  (P : LocalSolve X S) {x y z : X} {U V : Set X} {f g : (x : X) → S x}
theorem eventually_eq (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) (hg : ∀ y ∈ U, P.ok g y)
    (hx : x ∈ U) (he : f x = g x) : ∀ᶠ y in 𝓝 x, f y = g y := by
  obtain ⟨V, hxV, hV, hVU, h⟩ := P.domains x U hU hx
  exact Filter.eventually_of_mem (hV.mem_nhds hxV)
    (h.uniqueness (fun y hy => hf y (hVU hy)) (fun y hy => hg y (hVU hy)) x hxV he)
public structure Space (P : LocalSolve X S) where
  base : X
  val : S base
public def proj : P.Space → X := Space.base
public def graph (f : ∀ x, S x) (x : X) : P.Space := ⟨x, f x⟩
public instance : TopologicalSpace P.Space where
  IsOpen W := ∀ (U : Set X), IsOpen U → ∀ f, (∀ y ∈ U, P.ok f y) →
    ∀ x ∈ U, P.graph f x ∈ W → ∀ᶠ y in 𝓝 x, P.graph f y ∈ W
  isOpen_univ := by simp
  isOpen_inter _ _ hw hw' _ hu _ hf _ hx h :=
    (hw _ hu _ hf _ hx h.1).and (hw' _ hu _ hf _ hx h.2)
  isOpen_sUnion _ h _ hu _ hf _ hx := by
    rintro ⟨s, hs, hxs⟩
    exact (h s hs _ hu _ hf _ hx hxs).mono fun _ hh => ⟨s, hs, hh⟩
theorem proj_continuous : Continuous P.proj := by
  apply continuous_def.2
  intro W hW U _ f _ x _ hx
  exact hW.mem_nhds hx
theorem graph_continuous (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    ContinuousOn (P.graph f) U := by
  rw [hU.continuousOn_iff]
  intro x hx
  rw [continuousAt_def]
  intro W hW
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.mp hW
  exact (hV U hU f hf x hx hxV).mono fun _ hh => hVW hh
theorem graph_open (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    IsOpen (P.graph f '' U) := by
  rintro V hV g hg x hx ⟨y, hy, h⟩
  have e : y = x := congrArg P.proj h
  subst y
  have hxfg : f x = g x := by simpa [graph] using h
  have he := P.eventually_eq (hU.inter hV)
    (fun y hy => hf y hy.1) (fun y hy => hg y hy.2) ⟨hy, hx⟩ hxfg
  filter_upwards [hU.mem_nhds hy, he] with y hy hef
  exact ⟨y, hy, by simp [graph, hef]⟩
theorem graph_isOpenMap (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    IsOpenMap (fun x : U => P.graph f x) := by
  intro V hV
  rw [← image_image]
  exact P.graph_open (hU.isOpenMap_subtype_val V hV)
    (by rintro _ ⟨x, _, rfl⟩; exact hf x x.property)
private lemma isOpenMap_pair {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (h : A × B → C) (hh : ∀ b, IsOpenMap fun a => h (a, b)) :
    IsOpenMap h := by
  intro U hU
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨⟨a, b⟩, ha, rfl⟩
  have hopen : IsOpen ((fun a => h (a, b)) '' ((fun a => (a, b)) ⁻¹' U)) :=
    hh b _ (hU.preimage (continuous_id.prodMk continuous_const))
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨a, ha, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(u, b), hu, rfl⟩
theorem covering : IsCoveringMap P.proj := by
  intro x
  obtain ⟨U, hx, hU, _, h⟩ := P.domains x univ isOpen_univ (mem_univ x)
  choose f hf hinit using h.existence x hx
  let j : U × S x → P.proj ⁻¹' U :=
    fun (y, s) => ⟨P.graph (f s) y, y.property⟩
  have hbij : Function.Bijective j := by
    constructor
    · rintro ⟨y, s⟩ ⟨z, t⟩ he
      have eq : y = z := Subtype.ext (congrArg (P.proj ∘ Subtype.val) he)
      subst z
      have eq : f s y = f t y := by simpa [j, graph] using he
      have eq := h.uniqueness (hf s) (hf t) y y.property eq x hx
      simpa [hinit] using eq
    · rintro ⟨⟨y, t⟩, hy⟩
      obtain ⟨g, hg, hgy⟩ := h.existence y hy t
      refine ⟨(⟨y, hy⟩, g x), Subtype.ext ?_⟩
      change P.graph (f (g x)) y = _
      have eq := h.uniqueness (hf (g x)) hg x hx (hinit _) y hy
      simp [graph, eq, hgy]
  let : TopologicalSpace (S x) := ⊥
  have : DiscreteTopology (S x) := ⟨rfl⟩
  have hc : Continuous j := continuous_prod_of_discrete_right.2 fun s =>
    (P.graph_continuous hU (hf s)).domRestrict.subtype_mk _
  have ho : IsOpenMap j := isOpenMap_pair _ fun s =>
    (P.graph_isOpenMap hU (hf s)).subtype_mk _
  let e := (Equiv.ofBijective j hbij).toHomeomorphOfContinuousOpen hc ho
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := S x)
  refine ⟨inferInstance, U, hx, hU, hU.preimage P.proj_continuous, e.symm, ?_⟩
  intro t
  obtain ⟨a, rfl⟩ := e.surjective t
  rw [e.symm_apply_apply]
  rfl
public def fiber (x : X) : S x ≃ P.proj ⁻¹' {x} :=
  Equiv.ofBijective (fun s => ⟨⟨x, s⟩, rfl⟩) <| by
    constructor
    · intro a b he
      have h := congrArg Subtype.val he
      exact eq_of_heq (Space.mk.inj h).2
    · rintro ⟨⟨y, s⟩, hy⟩
      change y = x at hy
      subst y
      exact ⟨s, rfl⟩
public def transport (p : Path.Homotopic.Quotient x y) : S x ≃ S y :=
  (P.fiber x).trans ((Equiv.ofBijective _ (P.covering.monodromy_bijective p)).trans
    (P.fiber y).symm)
theorem fiber_transport (p : Path.Homotopic.Quotient x y) (s : S x) :
    P.fiber y (P.transport p s) = P.covering.monodromy p (P.fiber x s) := by simp [transport]
@[simp]
theorem transport_refl (x : X) (s : S x) :
    P.transport (.refl x) s = s := (P.fiber x).injective <| by
  rw [P.fiber_transport, P.covering.monodromy_refl, id_eq]
theorem transport_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (s : S x) :
    P.transport (p.trans q) s = P.transport q (P.transport p s) :=
  (P.fiber z).injective <| by
    rw [P.fiber_transport, P.covering.monodromy_trans_apply, P.fiber_transport, P.fiber_transport]
theorem transport_solution (p : Path x y) (hU : IsOpen U) (hp : ∀ t, p t ∈ U)
    (hf : ∀ y ∈ U, P.ok f y) : P.transport (.mk p) (f x) = f y := by
  let q : Path (P.graph f x) (P.graph f y) :=
    p.map' <| (P.graph_continuous hU hf).mono (by rintro _ ⟨t, rfl⟩; exact hp t)
  apply (P.fiber y).injective
  rw [P.fiber_transport]
  apply P.covering.monodromy_eq_of_map_eq (.mk q)
  erw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl
end LocalSolve
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Chart ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
public structure RegChart (k : Reg) (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn : RegOn k toOpenPartialHomeomorph source
  regOn_symm : RegOn k toOpenPartialHomeomorph.symm target
public abbrev Chart (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] := RegChart .hol X Y
variable {k l : Reg}
  {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x : X} {y : Y}
namespace RegChart
variable (e : RegChart k X Y)
public def coeFn : X → Y := e.toOpenPartialHomeomorph
public instance : CoeFun (RegChart k X Y) fun _ => X → Y := ⟨coeFn⟩
protected def symm : RegChart k Y X :=
  ⟨e.toOpenPartialHomeomorph.symm, e.regOn_symm, e.regOn⟩
@[simp] lemma symm_symm : e.symm.symm = e := rfl
@[simp] lemma symm_source : e.symm.source = e.target := rfl
@[simp] lemma symm_target : e.symm.target = e.source := rfl
@[simp] lemma coe_toOpenPartialHomeomorph : ⇑e.toOpenPartialHomeomorph = e := rfl
@[simp] lemma coe_toOpenPartialHomeomorph_symm : ⇑e.toOpenPartialHomeomorph.symm = e.symm := rfl
@[simp] lemma map_source (hx : x ∈ e.source) : e x ∈ e.target := e.map_source' hx
@[simp] lemma map_target (hy : y ∈ e.target) : e.symm y ∈ e.source := e.map_target' hy
@[simp] lemma left_inv (hx : x ∈ e.source) : e.symm (e x) = x := e.left_inv' hx
@[simp] lemma right_inv (hy : y ∈ e.target) : e (e.symm y) = y := e.right_inv' hy
lemma eventually_left_inv (hx : x ∈ e.source) : ∀ᶠ z in 𝓝 x, e.symm (e z) = z :=
  (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz
lemma eventually_right_inv (hy : y ∈ e.target) : ∀ᶠ z in 𝓝 y, e (e.symm z) = z :=
  e.symm.eventually_left_inv hy
lemma regAt (hx : x ∈ e.source) : RegAt k (fun x => e x) x := e.regOn hx
lemma symm_regAt (hy : y ∈ e.target) : RegAt k (fun y => e.symm y) y :=
  e.symm.regAt hy
lemma smoothAt (hx : x ∈ e.source) : SmoothAt e x := (e.regAt hx).smoothAt
protected lemma continuousAt (hx : x ∈ e.source) : ContinuousAt e x :=
  (e.regAt hx).continuousAt
lemma map_nhds_eq (hx : x ∈ e.source) : Filter.map e (𝓝 x) = 𝓝 (e x) :=
  e.toOpenPartialHomeomorph.map_nhds_eq hx
lemma regAt_comp_iff (le : l ≤ k) (hx : x ∈ e.source) {g : Y → Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x) := by
  refine ⟨fun h => ?_, fun h => h.comp ((e.regAt hx).mono le)⟩
  have he := e.map_source hx
  have h' : RegAt l (g ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)
lemma regAt_postcomp_iff (le : l ≤ k) {f : Z → X} {z : Z}
    (h : ∀ᶠ w in 𝓝 z, f w ∈ e.source) :
    RegAt l (e ∘ f) z ↔ RegAt l f z :=
  ⟨fun hf => (((e.symm_regAt (e.map_source h.self_of_nhds)).mono le).comp (f := e ∘ f) hf).congr
      (h.mono fun _ hw => e.left_inv hw),
    fun hf => ((e.regAt h.self_of_nhds).mono le).comp hf⟩
public def ofLE (le : l ≤ k) : RegChart l X Y :=
  ⟨e.toOpenPartialHomeomorph, e.regOn.of_le le, e.regOn_symm.of_le le⟩
@[simp] lemma ofLE_source (le : l ≤ k) : (e.ofLE le).source = e.source := rfl
@[simp] lemma ofLE_target (le : l ≤ k) : (e.ofLE le).target = e.target := rfl
@[simp] lemma coe_ofLE (le : l ≤ k) : ⇑(e.ofLE le) = e := rfl
@[simp] lemma coe_ofLE_symm (le : l ≤ k) : ⇑(e.ofLE le).symm = e.symm := rfl
section
variable (k X)
protected def refl : RegChart k X X :=
  ⟨.refl _, regOn_id, regOn_id⟩
@[simp] lemma refl_source : (RegChart.refl k X).source = univ := rfl
@[simp] lemma refl_target : (RegChart.refl k X).target = univ := rfl
@[simp] lemma refl_symm : (RegChart.refl k X).symm = RegChart.refl k X := rfl
@[simp] lemma coe_refl : ⇑(RegChart.refl k X) = id := rfl
end
section
variable (e' : RegChart k Y Z)
protected def trans : RegChart k X Z where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  regOn := by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ hx => (e'.regAt hx.2).comp (e.regAt hx.1)
  regOn_symm := by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ hz => (e.symm_regAt hz.2).comp (e'.symm_regAt hz.1)
@[simp] lemma trans_source : (e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  OpenPartialHomeomorph.trans_source _ _
@[simp] lemma trans_target : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target _ _
@[simp] lemma coe_trans : ⇑(e.trans e') = e' ∘ e := rfl
@[simp] lemma coe_trans_symm : ⇑(e.trans e').symm = e.symm ∘ e'.symm := rfl
end
section
variable (s : Set X)
protected def restr : RegChart k X Y where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restr s
  regOn := by
    rw [OpenPartialHomeomorph.restr_source]
    exact e.regOn.mono inter_subset_left
  regOn_symm := by
    rw [OpenPartialHomeomorph.restr_target]
    exact e.regOn_symm.mono inter_subset_left
@[simp] lemma restr_source : (e.restr s).source = e.source ∩ interior s :=
  OpenPartialHomeomorph.restr_source _ _
@[simp] lemma restr_target : (e.restr s).target = e.target ∩ e.symm ⁻¹' interior s :=
  OpenPartialHomeomorph.restr_target _ _
@[simp] lemma coe_restr : ⇑(e.restr s) = e := rfl
@[simp] lemma coe_restr_symm : ⇑(e.restr s).symm = e.symm := rfl
end
section
variable (e' : RegChart k Z W)
protected def prod : RegChart k (X × Z) (Y × W) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
  regOn _ h := ((e.regAt h.1).comp regAt_fst).prodMk ((e'.regAt h.2).comp regAt_snd)
  regOn_symm _ h := ((e.symm_regAt h.1).comp regAt_fst).prodMk ((e'.symm_regAt h.2).comp regAt_snd)
@[simp] lemma prod_source : (e.prod e').source = e.source ×ˢ e'.source := rfl
@[simp] lemma prod_target : (e.prod e').target = e.target ×ˢ e'.target := rfl
@[simp] lemma prod_apply (x : X × Z) : e.prod e' x = (e x.1, e' x.2) := rfl
@[simp] lemma prod_symm_apply (y : Y × W) :
    (e.prod e').symm y = (e.symm y.1, e'.symm y.2) := rfl
end
section
variable (h : X ≃ₜ Y) (h₁ : ∀ x, RegAt k h x) (h₂ : ∀ y, RegAt k h.symm y)
public def ofHomeomorph : RegChart k X Y :=
  ⟨h.toOpenPartialHomeomorph, fun _ _ => h₁ _, fun _ _ => h₂ _⟩
@[simp] lemma ofHomeomorph_source : (ofHomeomorph h h₁ h₂).source = univ := rfl
@[simp] lemma ofHomeomorph_target : (ofHomeomorph h h₁ h₂).target = univ := rfl
@[simp] lemma coe_ofHomeomorph : ⇑(ofHomeomorph h h₁ h₂) = h := rfl
@[simp] lemma coe_ofHomeomorph_symm : ⇑(ofHomeomorph h h₁ h₂).symm = h.symm := rfl
end
end RegChart
section
variable (e : PartialEquiv X Y) (hs : IsOpen e.source) (ht : IsOpen e.target)
  (hf : RegOn k e e.source) (hg : RegOn k e.symm e.target)
public def RegChart.ofPartialEquiv : RegChart k X Y where
  toPartialEquiv := e
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn
  open_source := hs
  open_target := ht
  regOn := hf
  regOn_symm := hg
end
section
variable (s : Set X) (hs : s.Nonempty)
public def Chart.subtype : Chart s X := by
  classical
  let g : X → s := fun x => if h : x ∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
  have hg : ∀ x ∈ interior s, (g x : X) = x :=
    fun x hx => by simp [g, interior_subset hx]
  let e : PartialEquiv s X := {
    toFun := Subtype.val
    invFun := g
    source := Subtype.val ⁻¹' interior s
    target := interior s
    map_source' := fun _ hx => hx
    map_target' := fun x hx => show (g x : X) ∈ interior s by rwa [hg x hx]
    left_inv' := fun _ hx => Subtype.ext (hg _ hx)
    right_inv' := fun _ hx => hg _ hx
  }
  exact RegChart.ofPartialEquiv e (isOpen_interior.preimage continuous_subtype_val)
    isOpen_interior (fun _ _ => regAt_subtype_val)
    (fun _ hx => regAt_subtype.mpr <| regAt_id.congr
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))
@[simp] lemma Chart.subtype_source : (Chart.subtype s hs).source = Subtype.val ⁻¹' interior s :=
  rfl
@[simp] lemma Chart.subtype_target : (Chart.subtype s hs).target = interior s := rfl
@[simp] lemma Chart.coe_subtype : ⇑(Chart.subtype s hs) = Subtype.val := rfl
end
lemma regAt_restrict {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) {f : X → Y} :
    RegAt k (s.domRestrict f) x ↔ RegAt k f (x : X) :=
  (Chart.subtype s ⟨_,x.2⟩).regAt_comp_iff (g := f) (x := x) (Reg.le_hol k)
    (mem_interior_iff_mem_nhds.mpr hs)
namespace Plots
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (e : ∀ i, OpenPartialHomeomorph A (T i))
public def ofAtlas : Plots A :=
  initial (fun i => e i) (fun i => (e i).source)
public def chartOfAtlas
    (h : ∀ i j, RegOn k ((e j) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (e j).source))
    (i : I) : letI := ofAtlas e; RegChart k A (T i) := by
  letI := ofAtlas e
  refine ⟨e i, ?_, ?_⟩
  · exact regOn_initial (fun j => e j) (fun j => (e j).source) i
      (e i).open_source (e i).continuousOn
  · intro y hy
    exact regAt_initial (fun j => e j) (fun j => (e j).source)
      (((e i).open_target.eventually_mem hy).mono fun _ hz =>
        ⟨(e i).symm.continuousAt hz, fun j hj => h i j ⟨hz,hj⟩⟩)
end Plots
section
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Plots E] [Plots F]
namespace RegChart
section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  (e : RegChart k E F) {x : E}
lemma leftInverse_fderiv (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) :
    Function.LeftInverse (fderiv 𝕜 e.symm (e x)) (fderiv 𝕜 e x) := by
  have h := (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inv hx))
  exact fun v => DFunLike.congr_fun h v
public def fderivEquivOf (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) : E ≃L[𝕜] F :=
  .equivOfInverse (fderiv 𝕜 e x) (fderiv 𝕜 e.symm (e x))
    (e.leftInverse_fderiv hx hf hg)
    (by simpa only [Function.RightInverse, symm_symm, e.left_inv hx] using
      e.symm.leftInverse_fderiv (e.map_source hx) hg (by simpa [e.left_inv hx] using hf))
end
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {x : E}
section
variable [IsSmoothModel E] [IsSmoothModel F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : RegChart k E F)
public def fderivEquiv (hx : x ∈ e.source) : E ≃L[ℝ] F :=
  e.fderivEquivOf hx (e.regAt hx).differentiableAt
    (e.symm_regAt (e.map_source hx)).differentiableAt
lemma fderivEquiv_eq (hx : x ∈ e.source) :
    (e.fderivEquiv hx).toContinuousLinearMap = fderiv ℝ e x := rfl
end
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (e : Chart E F)
public def fderivEquivC (hx : x ∈ e.source) : E ≃L[ℂ] F :=
  e.fderivEquivOf hx (e.regAt hx).analyticAt.differentiableAt
    (e.symm_regAt (e.map_source hx)).analyticAt.differentiableAt
lemma fderivEquivC_eq (hx : x ∈ e.source) :
    (e.fderivEquivC hx).toContinuousLinearMap = fderiv ℂ e x := rfl
end RegChart
namespace Chart
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L : E ≃L[ℂ] F)
public def ofCLE : Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)
@[simp] lemma ofCLE_source : (ofCLE L).source = univ := rfl
@[simp] lemma ofCLE_target : (ofCLE L).target = univ := rfl
@[simp] lemma coe_ofCLE : ⇑(ofCLE L) = L := rfl
@[simp] lemma coe_ofCLE_symm : ⇑(ofCLE L).symm = L.symm := rfl
end Chart
end
public def HasDim (x : X) (n : ℕ) : Prop :=
  ∃ e : Chart X (Cn n), x ∈ e.source
public class CManifold (X : Type*) [TopologicalSpace X] [Plots X] : Prop where
  exists_dim (x : X) : ∃ n, HasDim x n
public def PureDim (X : Type*) [TopologicalSpace X] [Plots X] (n : ℕ) : Prop :=
  ∀ x : X, HasDim x n
public def cdim (x : X) : ℕ :=
  open scoped Classical in
  if h : ∃ n, HasDim x n then h.choose else 0
variable {n m : ℕ}
lemma PureDim.cManifold (h : PureDim X n) : CManifold X :=
  ⟨fun x => ⟨n, h x⟩⟩
lemma HasDim.eventually (h : HasDim x n) : ∀ᶠ z in 𝓝 x, HasDim z n := by
  obtain ⟨e,hx⟩ := h
  exact (e.open_source.eventually_mem hx).mono fun _ hz => ⟨e,hz⟩
lemma RegChart.hasDim_iff (e : Chart X Y) (hx : x ∈ e.source) :
    HasDim (e x) n ↔ HasDim x n := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e.trans f, ?_⟩
    rw [e.trans_source]
    exact ⟨hx,hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨e.symm.trans f, ?_⟩
    rw [RegChart.trans_source]
    exact ⟨e.map_source hx, mem_preimage.mpr (by rwa [e.left_inv hx])⟩
lemma HasDim.unique (hn : HasDim x n) (hm : HasDim x m) : n = m := by
  obtain ⟨e,hx⟩ := hn
  obtain ⟨f,hf⟩ := (e.hasDim_iff hx).mpr hm
  simpa only [Cn, Module.finrank_pi, Fintype.card_fin] using
    (f.fderivEquivC hf).toLinearEquiv.finrank_eq
lemma HasDim.cdim_eq (h : HasDim x n) : cdim x = n := by
  have he : ∃ n, HasDim x n := ⟨n,h⟩
  rw [cdim, dif_pos he]
  exact he.choose_spec.unique h
lemma hasDim_cdim [CManifold X] (x : X) : HasDim x (cdim x) := by
  obtain ⟨n,hn⟩ := CManifold.exists_dim x
  rwa [hn.cdim_eq]
lemma cdim_eventually [CManifold X] (x : X) : ∀ᶠ z in 𝓝 x, cdim z = cdim x :=
  (hasDim_cdim x).eventually.mono fun _ hz => hz.cdim_eq
lemma hasDim_iff [CManifold X] : HasDim x n ↔ cdim x = n :=
  ⟨HasDim.cdim_eq, fun h => h ▸ hasDim_cdim x⟩
section Model
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]
lemma pureDim_model : PureDim E (Module.finrank ℂ E) :=
  fun x => ⟨Chart.ofCLE (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv, mem_univ x⟩
public instance (priority := 100) : CManifold E :=
  (pureDim_model E).cManifold
lemma cdim_model (x : E) : cdim x = Module.finrank ℂ E := (pureDim_model E x).cdim_eq
end Model
lemma pureDim_cn (n : ℕ) : PureDim (Cn n) n :=
  fun x => ⟨RegChart.refl _ _, mem_univ x⟩
lemma pureDim_complex : PureDim ℂ 1 := by simpa using pureDim_model ℂ
lemma HasDim.prod (hx : HasDim x n) (hy : HasDim y m) : HasDim (x,y) (n+m) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨f,hy⟩ := hy
  apply ((e.prod f).hasDim_iff (x := (x,y)) ⟨hx,hy⟩).mp
  have hd : PureDim (Cn n × Cn m) (n + m) := by
    simpa only [Cn, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using
      pureDim_model (Cn n × Cn m)
  exact hd _
lemma PureDim.prod (h : PureDim X n) (h' : PureDim Y m) : PureDim (X × Y) (n+m) :=
  fun z => (h z.1).prod (h' z.2)
public instance [CManifold X] [CManifold Y] : CManifold (X × Y) :=
  ⟨fun z => ⟨_, (hasDim_cdim z.1).prod (hasDim_cdim z.2)⟩⟩
lemma cdim_prod [CManifold X] [CManifold Y] (z : X × Y) :
    cdim z = cdim z.1 + cdim z.2 :=
  ((hasDim_cdim z.1).prod (hasDim_cdim z.2)).cdim_eq
lemma hasDim_subtype {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) :
    HasDim x n ↔ HasDim (x : X) n :=
  ((Chart.subtype s ⟨_,x.2⟩).hasDim_iff (x := x) (mem_interior_iff_mem_nhds.mpr hs)).symm
lemma PureDim.subtype (h : PureDim X n) {s : Set X} (hs : IsOpen s) : PureDim s n :=
  fun x => (hasDim_subtype (hs.mem_nhds x.2)).mpr (h x)
lemma cManifold_subtype [CManifold X] {s : Set X} (hs : IsOpen s) : CManifold s :=
  ⟨fun x => ⟨_, (hasDim_subtype (hs.mem_nhds x.2)).mpr (hasDim_cdim _)⟩⟩
public instance [CManifold X] (s : TopologicalSpace.Opens X) : CManifold s :=
  cManifold_subtype s.isOpen
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Basic ===
section
section
noncomputable section
open Set Topology Filter
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
public class IsAnalyticCurve (C : Type*) [TopologicalSpace C] [Plots C] : Prop where
  charts (x : C) : ∃ e : Chart C ℂ, x ∈ e.source
variable {C : Type*} [TopologicalSpace C] [Plots C]
public instance : IsAnalyticCurve ℂ := ⟨fun _ => ⟨RegChart.refl .., mem_univ _⟩⟩
theorem isAnalyticCurve_iff : IsAnalyticCurve C ↔ PureDim C 1 := by
  constructor
  · intro h x
    obtain ⟨e, hx⟩ := h.charts x
    exact (e.hasDim_iff hx).mp (pureDim_complex _)
  · intro h
    constructor
    intro x
    obtain ⟨e, hx⟩ := h x
    obtain ⟨L : Cn 1 ≃L[ℂ] ℂ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜 := ℂ) (E := Cn 1) (F := ℂ) (by simp [Cn])
    refine ⟨e.trans (Chart.ofCLE L), ?_⟩
    simpa using hx
namespace IsAnalyticCurve
theorem of_isOpen [h : IsAnalyticCurve C] {U : Set C} (hU : IsOpen U) :
    IsAnalyticCurve U :=
  isAnalyticCurve_iff.mpr ((isAnalyticCurve_iff.mp h).subtype hU)
variable [IsAnalyticCurve C]
theorem disk (x : C) {U : Set C} (hU : U ∈ 𝓝 x) :
    ∃ (e : Chart C ℂ) (r : ℝ), x ∈ e.source ∧ e.source ⊆ U ∧
      e.target = Metric.ball (e x) r := by
  obtain ⟨f, hx⟩ := charts x
  have hf : f.target ∩ (f.symm ⁻¹' U) ∈ 𝓝 (f x) := inter_mem
    (f.open_target.mem_nhds (f.map_source hx))
    ((f.symm.continuousAt (f.map_source hx)) (by rwa [f.left_inv hx]))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨(f.symm.restr (Metric.ball (f x) r)).symm, r, ?_, ?_, ?_⟩
  · simpa [Metric.isOpen_ball.interior_eq] using And.intro hx hr
  · simp only [RegChart.symm_source, RegChart.restr_target, RegChart.symm_target,
      RegChart.symm_symm, Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy, hfy⟩
    have : f.symm (f y) ∈ U := (h hfy).2
    rwa [f.left_inv hy] at this
  · simp only [RegChart.symm_target, RegChart.restr_source,
      Metric.isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)
theorem locally : LocallyPathConnectedSpace C := by
  refine ⟨fun x => ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩⟩
  · obtain ⟨e, _, hx, hsub, ht⟩ := disk x hU
    refine ⟨e.source, ⟨e.open_source.mem_nhds hx, ?_⟩, hsub⟩
    have he : Convex ℝ e.target := ht ▸ convex_ball ..
    have := (he.isPathConnected ⟨_, e.map_source hx⟩).image' e.symm.regOn.continuousOn
    rw [← show _ = e.source from e.symm.image_source_eq_target]; exact this
  · rintro ⟨_, ⟨h, _⟩, h'⟩
    exact mem_of_superset h h'
end IsAnalyticCurve
theorem chart_const {e : Chart C ℂ} (hc : IsPreconnected e.target)
    {g : C → ℂ}
    (hd : ∀ (p : ℂ → C) z, p z ∈ e.source → HolAt p z →
      HasDerivAt (fun t => g (p t)) 0 z)
    {x y : C} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    g x = g y := by
  have h : ∀ z ∈ e.target, HasDerivAt (fun t => g (e.symm t)) 0 z :=
    fun _ hz => hd _ _ (e.map_target hz) (e.symm_regAt hz)
  have := e.open_target.is_const_of_deriv_eq_zero hc
    (fun _ hz => (h _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h _ hz).deriv) (e.map_source hx) (e.map_source hy)
  rwa [e.left_inv hx, e.left_inv hy] at this
section
variable [IsAnalyticCurve C] {x : C}
theorem PathFn.const_of_deriv_zero {F : PathFn x ℂ}
    (h : ∀ ⦃y⦄ (γ : πpath x y), HasPathDerivAt F γ (fun _ _ => 0))
    {y} (γ : πpath x y) : F γ = F (.refl x) := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  apply constant
  intro y γ
  obtain ⟨g, hg, _⟩ := h γ
  obtain ⟨e, _, hy, hsub, ht⟩ := IsAnalyticCurve.disk y hg.exists_eventually
  apply hg.congr
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  refine (chart_const ?_ ?_ hz hy).trans hg.self
  · exact ht ▸ (convex_ball ..).isPreconnected
  · intro p t hpt hp
    obtain ⟨δ, hδ⟩ := hsub hpt
    exact (h _).deriv hδ hp rfl
theorem PathFn.unique (F G : PathFn x ℂ)
    (hx : F (.refl x) = G (.refl x))
    (h : ∀ ⦃y⦄ (γ : πpath x y), ∃ ω, HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω)
    {y} (γ : πpath x y) : F γ = G γ := by
  rw [← sub_eq_zero]
  refine (const_of_deriv_zero (F := fun _ δ => F δ - G δ) ?_ γ).trans (sub_eq_zero.mpr hx)
  intro y δ
  obtain ⟨_, h₁, h₂⟩ := h δ
  simpa using h₁.sub h₂
theorem PathFn.unique_all {F G : PathFn x ℂ}
    (hx : F (.refl x) = G (.refl x))
    (h : ∀ ⦃y⦄ (γ : πpath x y), ∃ ω, HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω) :
    ∀ ⦃y⦄ (γ : πpath x y), F γ = G γ :=
  fun _ γ => unique F G hx h γ
end
namespace Iterated
public def rhs (s : List (OneForm C) → ℂ) (l : List (OneForm C)) (p : ℂ → C) (z : ℂ) : ℂ :=
  match l with
  | [] => 0
  | ω :: t => ω.eval p z * s t
public def Solves (g : C → List (OneForm C) → ℂ) (x : C) : Prop :=
  ∀ ⦃p z⦄, p z = x → HolAt p z → ∀ l,
    HasDerivAt (fun t => g (p t) l) (rhs (g x) l p z) z
private theorem disk_solution
    (p : ℂ → C) (B : Set ℂ) (hB : ∃ a r, B = Metric.ball a r) (hp : HolOn p B)
    (z₀ : ℂ) (s : List (OneForm C) → ℂ) :
    ∃ f : ℂ → List (OneForm C) → ℂ, f z₀ = s ∧
      ∀ l z, z ∈ B → HasDerivAt (fun t => f t l) (rhs (f z) l p z) z := by
  let D := {g : ℂ → ℂ // DifferentiableOn ℂ g B}
  have step (g : D) (ω : OneForm C) (c : ℂ) :
      ∃ h : D, h.1 z₀ = c ∧ ∀ z ∈ B, HasDerivAt h.1 (ω.eval p z * g.1 z) z := by
    have hd : DifferentiableOn ℂ (fun z => ω.eval p z * g.1 z) B :=
      (fun z hz =>
        (ω.analytic (hp hz)).differentiableAt.differentiableWithinAt.mul (g.2 z hz))
    obtain ⟨a, r, rfl⟩ := hB
    obtain ⟨h, h₀, hh⟩ := hd.isExactOn_ball.with_val_at z₀ c
    exact ⟨⟨h, fun z hz => (hh z hz).differentiableAt.differentiableWithinAt⟩, h₀, hh⟩
  choose stepFn init der using step
  let f : List (OneForm C) → D := List.rec
    ⟨fun _ => s [], differentiableOn_const _⟩
    (fun ω t g => stepFn g ω (s (ω :: t)))
  refine ⟨fun z l => (f l).1 z, ?_, ?_⟩
  · funext l
    cases l with
    | nil => rfl
    | cons ω t => exact init (f t) ω _
  · rintro (_|⟨ω, t⟩) z hz
    · exact hasDerivAt_const ..
    · exact der (f t) ω _ z hz
private theorem domain {e : Chart C ℂ} (ht : ∃ a r, e.target = Metric.ball a r) :
    LocalSolve.IsDomain (S := fun _ => _) Solves e.source := by
  constructor
  · intro x hx s
    obtain ⟨f, hfx, hf⟩ := disk_solution e.symm e.target ht e.symm.regOn (e x) s
    refine ⟨fun y => f (e y), ?_, hfx⟩
    rintro _ hy p z rfl hp l
    let q := fun t => e (p t)
    have hq : AnalyticAt ℂ q z := ((e.regAt hy).comp hp).analyticAt
    have hqz : q z ∈ e.target := e.map_source hy
    have eq : p =ᶠ[𝓝 z] e.symm ∘ q :=
      (hp.continuousAt.tendsto.eventually (e.eventually_left_inv hy)).mono fun _ h => h.symm
    have dr : rhs (f (q z)) l p z = rhs (f (q z)) l e.symm (q z) * deriv q z := by
      cases l with
      | nil => simp [rhs]
      | cons ω t =>
        simp only [rhs]
        rw [ω.congr hp eq, ω.comp (e.symm_regAt hqz) hq]
        ring
    rw [dr]
    exact (hf l _ hqz).comp z hq.differentiableAt.hasDerivAt
  · intro f g hf hg x hx he y hy
    funext l
    have aux (l : List (OneForm C)) (hr : ∀ p z, p z ∈ e.source →
        rhs (f (p z)) l p z = rhs (g (p z)) l p z) (y) (hy : y ∈ e.source) :
        f y l = g y l := by
      have hc : IsPreconnected e.target := by
        obtain ⟨a, r, eq⟩ := ht
        exact eq ▸ (convex_ball ..).isPreconnected
      rw [← sub_eq_zero, chart_const (g := fun y => f y l - g y l) hc _ hy hx, he, sub_self]
      intro p z hzp hp
      have := (hf _ hzp rfl hp l).sub (hg _ hzp rfl hp l)
      rw [hr p z hzp, sub_self] at this
      exact this
    induction l generalizing y with
    | nil => exact aux [] (fun _ _ _ => rfl) y hy
    | cons ω l ih =>
      exact aux _ (fun p z h => by simp [rhs, ih (p z) h]) y hy
public def ode [IsAnalyticCurve C] : LocalSolve C (fun _ => List (OneForm C) → ℂ) where
  ok := Solves
  domains x _ h hx := by
    obtain ⟨e, r, hxe, hsub, ht⟩ := IsAnalyticCurve.disk x (h.mem_nhds hx)
    exact ⟨e.source, hxe, e.open_source, hsub, domain ⟨_, r, ht⟩⟩
public def initial : List (OneForm C) → ℂ
  | [] => 1
  | _ :: _ => 0
end Iterated
open Iterated
variable {x y : C}
open Classical in
public def iteratedIntegral (γ : πpath x y) : List (OneForm C) → ℂ :=
  if _ : IsAnalyticCurve C then ode.transport γ initial else 0
variable [IsAnalyticCurve C]
theorem iteratedIntegral_eq (γ : πpath x y) :
    iteratedIntegral γ = ode.transport γ initial :=
  dif_pos (show IsAnalyticCurve C from inferInstance)
theorem iteratedIntegral_refl (x : C) :
    iteratedIntegral (.refl x) = initial := by
  rw [iteratedIntegral_eq, LocalSolve.transport_refl]
@[simp] theorem iteratedIntegral_refl_cons (x : C) (ω : OneForm C) (l) :
    iteratedIntegral (.refl x) (ω :: l) = 0 := by rw [iteratedIntegral_refl]; rfl
theorem iteratedIntegral_deriv (γ : πpath x y) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ l) γ (rhs (iteratedIntegral γ) l) := by
  obtain ⟨U, hy, hU, _, h⟩ := ode.domains y univ isOpen_univ (mem_univ y)
  obtain ⟨g, hg, init⟩ := h.existence y hy (iteratedIntegral γ)
  refine ⟨fun x => g x l, ⟨U, hU.mem_nhds hy, ?_⟩, ?_⟩
  · intro _ p hp
    beta_reduce
    rw [iteratedIntegral_eq, LocalSolve.transport_trans, ← iteratedIntegral_eq,
      ← init, ode.transport_solution p hU hp hg]
  · rw [← init]
    exact fun _ _ e hp => hg y hy e hp l
theorem iteratedIntegral_deriv_cons (γ : πpath x y) (ω : OneForm C) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ (ω :: l)) γ
      (fun p z => ω.eval p z * iteratedIntegral γ l) :=
  iteratedIntegral_deriv γ _
@[simp] theorem iteratedIntegral_nil (γ : πpath x y) :
    iteratedIntegral γ [] = 1 := by
  refine (PathFn.const_of_deriv_zero
    (fun _ δ => iteratedIntegral_deriv δ []) γ).trans ?_
  rw [iteratedIntegral_refl]
  rfl
theorem iteratedIntegral_add (γ : πpath x y) (u : List (OneForm C)) (ω η : OneForm C)
    (v : List (OneForm C)) :
    iteratedIntegral γ (u ++ (ω + η) :: v) =
      iteratedIntegral γ (u ++ ω :: v) + iteratedIntegral γ (u ++ η :: v) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
          (fun _ _ _ _ => by simp [add_mul])⟩
  | cons α u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
          (fun _ _ _ _ => by rw [ih, mul_add])⟩
theorem iteratedIntegral_smul (γ : πpath x y) (u : List (OneForm C)) (c : ℂ) (ω : OneForm C)
    (v : List (OneForm C)) :
    iteratedIntegral γ (u ++ (c • ω) :: v) =
      c * iteratedIntegral γ (u ++ ω :: v) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).const_mul c).congr
          (fun _ _ _ _ => by simp [mul_assoc])⟩
  | cons α u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).const_mul c).congr
          (fun _ _ _ _ => by rw [ih, mul_left_comm])⟩
public def iteratedSlot (γ : πpath x y) (u v : List (OneForm C)) : OneForm C →ₗ[ℂ] ℂ where
  toFun ω := iteratedIntegral γ (u ++ ω :: v)
  map_add' _ _ := iteratedIntegral_add ..
  map_smul' _ _ := iteratedIntegral_smul ..
section Map
variable {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
theorem iteratedIntegral_map (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x)
    (l : List (OneForm D)) :
    iteratedIntegral (γ.map f) l = iteratedIntegral γ (l.map (OneForm.pull f hf)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    simp only [List.map_cons]
    revert y
    apply PathFn.unique_all
    · have : (Path.Homotopic.Quotient.refl x).map f = .refl (f x) := rfl
      simp [this]
    · intro y γ
      refine ⟨_, (iteratedIntegral_deriv_cons ..).map (hf _),
        (iteratedIntegral_deriv_cons ..).congr ?_⟩
      intro p z _ hp
      rw [OneForm.pull_eval _ _ _ hp, ih]
end Map
theorem single_deriv (γ : πpath x y) (ω : OneForm C) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ [ω]) γ ω.eval :=
  (iteratedIntegral_deriv_cons γ ω []).congr fun _ _ _ _ => by simp
theorem single_trans {z : C} (γ : πpath x y) (δ : πpath y z) (ω : OneForm C) :
    iteratedIntegral (γ.trans δ) [ω] = iteratedIntegral γ [ω] + iteratedIntegral δ [ω] := by
  revert z
  apply PathFn.unique_all
  · simp
  · intro _ δ
    exact ⟨_, (single_deriv ..).along,
      ((HasPathDerivAt.const ..).add (single_deriv ..)).congr
        (fun _ _ _ _ => by simp)⟩
omit [IsAnalyticCurve C] in
theorem pathDeriv_of_hol (f : C → ℂ) (hf : ∀ x, HolAt f x) (γ : πpath x y) :
    HasPathDerivAt (fun z _ => f z) γ (OneForm.d f hf).eval := by
  refine ⟨f, ⟨_, univ_mem, fun _ _ _ => rfl⟩, fun p z _ hp => ?_⟩
  rw [OneForm.d_eval _ _ hp]
  exact ((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt
theorem single_d (γ : πpath x y) (f : C → ℂ) (hf : ∀ x, HolAt f x) :
    iteratedIntegral γ [OneForm.d f hf] = f y - f x := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    exact ⟨_, single_deriv ..,
      ((pathDeriv_of_hol f hf γ).sub (.const ..)).congr (fun _ _ _ _ => by simp)⟩
theorem exists_primitive [ConnectedSpace C] (x : C) (ω : OneForm C)
    (h : ∀ γ : πpath x x, iteratedIntegral γ [ω] = 0) :
    ∃ f, ∃ hf, OneForm.d f hf = ω := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  have hpc : PathConnectedSpace C := .of_locallyPathConnectedSpace
  let γ (y : C) : πpath x y := .mk (PathConnectedSpace.somePath x y)
  let f y := iteratedIntegral (γ y) [ω]
  have u {y} (δ : πpath x y) : iteratedIntegral δ [ω] = f y := by
    apply add_right_cancel (b := iteratedIntegral (γ y).symm [ω])
    simp only [f, ← single_trans, h]
  have der (p : ℂ → C) z (hp : HolAt p z) :
      HasDerivAt (fun t => f (p t)) (ω.eval p z) z :=
    (single_deriv (γ (p z)) ω).deriv ⟨_, univ_mem, fun _ _ _ => u _⟩ hp rfl
  have hf y : HolAt f y := by
    obtain ⟨e, hy⟩ := IsAnalyticCurve.charts y
    unfold HolAt
    rw [← e.left_inv hy, ← e.symm.regAt_comp_iff le_rfl (e.map_source hy)]
    change HolAt _ _
    rw [holAt_iff]
    have hd : DifferentiableOn ℂ (f ∘ e.symm) e.target :=
      fun z hz => (der _ _ (e.symm_regAt hz)).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd e.open_target _ (e.map_source hy)
  refine ⟨f, hf, ?_⟩
  apply OneForm.ext; intro p z hp
  rw [OneForm.d_eval _ _ hp]
  exact (der p z hp).deriv
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Holonomy ===
section
section
noncomputable section
open Set Topology Filter
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {C α : Type*} [TopologicalSpace C] [Plots C] {x y z : C}
public def holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) : Series ℂ α b :=
  .of (fun l => iteratedIntegral γ (l.map ω))
theorem holonomy_apply {b : Bound} (ω : α → OneForm C) (γ : πpath x y) {l : List α}
    (hl : b.Allows l.length) :
    holonomy b ω γ l = iteratedIntegral γ (l.map ω) :=
  Series.of_apply _ hl
@[simp] theorem trunc_holonomy {b c : Bound} (h : b ≤ c) (ω : α → OneForm C)
    (γ : πpath x y) :
    Series.trunc h (holonomy c ω γ) = holonomy b ω γ :=
  Series.trunc_of ..
variable [IsAnalyticCurve C]
private theorem iteratedDeriv_multi (γ : πpath x y)
    (ω : OneForm C) (l : List (List (OneForm C))) :
    HasPathDerivAt
      (fun _ δ => (l.map fun w => iteratedIntegral δ (ω :: w)).sum) γ
      (fun p z => ω.eval p z * (l.map (iteratedIntegral γ)).sum) := by
  induction l with
  | nil => simp; exact .const ..
  | cons w l ih =>
    simpa only [List.map_cons, List.sum_cons, mul_add] using (iteratedIntegral_deriv_cons γ ω w).add ih
theorem iteratedIntegral_shuffle (γ : πpath x y) :
    IsShuffle (iteratedIntegral γ) := by
  refine ⟨iteratedIntegral_nil γ, ?_⟩
  intro u v
  induction u, v using shuffles_induction generalizing y with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons]
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, (iteratedIntegral_deriv_cons ..).mul (iteratedIntegral_deriv_cons ..)⟩
    refine ((iteratedDeriv_multi ..).add (iteratedDeriv_multi ..)).congr ?_
    intro p t _ _
    have h₁ := ih₁ γ
    have h₂ := ih₂ γ
    unfold shuffleSum at h₁ h₂
    rw [h₁, h₂]
    ring
theorem holonomy_shuffle (ω : α → OneForm C) (γ : πpath x y) :
    IsShuffle (holonomy .top ω γ) := by
  rw [show ⇑(holonomy .top ω γ) = fun w => iteratedIntegral γ (w.map ω) from
    funext (fun _ => holonomy_apply _ _ trivial)]
  exact (iteratedIntegral_shuffle γ).pull _
@[simp] theorem holonomy_nil (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    holonomy b ω γ [] = 1 := by simp [holonomy_apply]
@[simp] theorem aug_holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    Series.aug (holonomy b ω γ) = 1 :=
  holonomy_nil ..
@[simp] theorem holonomy_refl (b : Bound) (ω : α → OneForm C) (x : C) :
    holonomy b ω (.refl x) = 1 := by
  apply Series.ext; intro l hl
  rw [holonomy_apply _ _ hl]
  cases l <;> simp
variable {b : Bound} (ω : α → OneForm C)
theorem holonomy_deriv_cons (γ : πpath x y)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => holonomy b ω δ (a :: l)) γ
      (fun p z => (ω a).eval p z * holonomy b ω γ l) := by
  simp_rw [holonomy_apply _ _ hl,
    holonomy_apply _ _ (hl.mono (Nat.le_succ l.length))]
  exact iteratedIntegral_deriv_cons ..
theorem holonomy_mul_deriv_cons (γ : πpath x y) (R : Series ℂ α b)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => (holonomy b ω δ * R) (a :: l)) γ
      (fun p z => (ω a).eval p z * (holonomy b ω γ * R) l) := by
  simp only [Series.mul_apply _ _ hl, Series.mul_apply _ _ (hl.mono (Nat.le_succ l.length)),
    Series.sum_splits_cons, holonomy_nil, one_mul, Finset.mul_sum, ← mul_assoc]
  refine ((HasPathDerivAt.const γ _).add (HasPathDerivAt.sum
    (ω := fun i p z => ((ω a).eval p z * holonomy b ω γ i.1) * R i.2) ?_)).congr ?_
  · intro i hi
    refine (holonomy_deriv_cons ω γ a i.1 ?_).mul_const _
    have := Series.split_lengths hi
    exact hl.mono (by simp only [List.length_cons]; omega)
  · intro _ _ _ _
    rw [zero_add]
theorem holonomy_unique
    (F : PathFn x (Series ℂ α b))
    (hnil : ∀ ⦃y⦄ (γ : πpath x y), F γ [] = F (.refl x) [])
    (h : ∀ ⦃y⦄ (γ : πpath x y) a l, b.Allows (a :: l).length →
      HasPathDerivAt (fun _ δ => F δ (a :: l)) γ (fun p z => (ω a).eval p z * F γ l))
    (γ : πpath x y) :
    F γ = holonomy b ω γ * F (.refl x) := by
  apply Series.ext; intro l hl
  induction l generalizing y with
  | nil => simpa using hnil γ
  | cons a l ih =>
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, h γ a l hl, (holonomy_mul_deriv_cons ω γ _ a l hl).congr
        (fun _ _ _ _ => by rw [ih γ (hl.mono (Nat.le_succ l.length))])⟩
theorem holonomy_trans (b : Bound) (ω : α → OneForm C)
    (γ : πpath x y) (δ : πpath y z) :
    holonomy b ω (γ.trans δ) = holonomy b ω δ * holonomy b ω γ := by
  simpa using holonomy_unique ω (fun _ p => holonomy b ω (γ.trans p))
    (fun _ _ => by simp) (fun _ _ _ _ hl => (holonomy_deriv_cons ω _ _ _ hl).along) δ
theorem holonomy_isUnit (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    IsUnit (holonomy b ω γ) := by
  exact ⟨⟨holonomy b ω γ, holonomy b ω γ.symm, by rw [← holonomy_trans]; simp,
    by rw [← holonomy_trans]; simp⟩, rfl⟩
theorem iteratedIntegral_trans (γ : πpath x y) (δ : πpath y z) (l) :
    iteratedIntegral (γ.trans δ) l =
      ∑ p ∈ Series.splits l, iteratedIntegral δ p.1 * iteratedIntegral γ p.2 := by
  have h := congrArg (fun g : Words ℂ (OneForm C) => g l) (holonomy_trans .top id γ δ)
  simpa [Series.mul_apply, holonomy_apply] using h
theorem holonomy_map {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
    (b : Bound) (ω : α → OneForm D)
    (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x) :
    holonomy b ω (γ.map f) = holonomy b (fun i => OneForm.pull f hf (ω i)) γ := by
  apply Series.ext; intro _ hl
  rw [holonomy_apply _ _ hl, iteratedIntegral_map _ _ hf,
    List.map_map, holonomy_apply _ _ hl]
  rfl
open OneForm (d mul)
section
variable (f : C → ℂ) (hf : ∀ x, HolAt f x) (τ η : OneForm C)
theorem parts_head (γ : πpath x y) (l) :
    iteratedIntegral γ (d f hf :: η :: l) =
      f y * iteratedIntegral γ (η :: l) - iteratedIntegral γ (mul f hf η :: l) := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    refine ⟨_, iteratedIntegral_deriv_cons ..,
      (((pathDeriv_of_hol f hf _).mul (iteratedIntegral_deriv_cons ..)).sub
        (iteratedIntegral_deriv_cons ..)).congr ?_⟩
    intro p t e _
    rw [OneForm.mul_eval, e, mul_assoc]
    ring
theorem parts_tail (γ : πpath x y) (u) :
    iteratedIntegral γ (u ++ [τ, d f hf]) =
      iteratedIntegral γ (u ++ [mul f hf τ]) - f x * iteratedIntegral γ (u ++ [τ]) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((single_deriv ..).sub ((single_deriv ..).const_mul _)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, single_d]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub ((iteratedIntegral_deriv_cons ..).const_mul _)).congr ?_⟩
      intro p t _ _
      rw [ih]
      ring
theorem parts_inner (γ : πpath x y) (u l) :
    iteratedIntegral γ (u ++ τ :: d f hf :: η :: l) =
      iteratedIntegral γ (u ++ mul f hf τ :: η :: l) -
        iteratedIntegral γ (u ++ τ :: mul f hf η :: l) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, parts_head]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t _ _
      rw [ih, mul_sub]
end
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic KaehlerDifferential
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {α : Type*} {ω : α → Ω[A⁄k]}
theorem spanning_diff_induction
    (h : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    {motive : Ω[A⁄k] → Prop} (letter : ∀ a, motive (ω a)) (exactForm : ∀ a, motive (D k A a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (c : k) a, motive a → motive (c • a))
    (η : Ω[A⁄k]) : motive η := by
  have choose (z : HdR k A) : ∃ a, classOf k A a = z ∧ motive a := by
    have hz : z ∈ Submodule.span k (Set.range (fun a => classOf k A (ω a))) := h.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨a, rfl⟩ := e
      exact ⟨ω a, rfl, letter _⟩
    | zero => exact ⟨0, map_zero _, by simpa using exactForm 0⟩
    | add _ _ _ _ i j =>
      obtain ⟨a, rfl, ha⟩ := i; obtain ⟨b, rfl, hb⟩ := j
      exact ⟨_, map_add _ _ _, add _ _ ha hb⟩
    | smul c _ _ i =>
      obtain ⟨a, rfl, ha⟩ := i
      exact ⟨_, map_smul _ _ _, smul _ _ ha⟩
  obtain ⟨a, e, ha⟩ := choose (classOf k A η)
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq (LinearMap.range (D k A).toLinearMap)).mp e.symm
  change D k A b = η - a at hb
  simpa only [hb, sub_add_cancel] using add _ _ (exactForm b) ha
section
variable {ι : k →+* ℂ} [IsAnalyticCurve (Sol ι A)] {x y : Sol ι A}
public def regularPathFn (x y : Sol ι A) (w : List Ω[A⁄k]) : πpath x y → ℂ :=
  fun γ => iteratedIntegral γ (w.map (oneForm ι))
private theorem shorter_exact
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (u v : List Ω[A⁄k])
    (h : ∀ w : List Ω[A⁄k], w.length ≤ u.length + v.length → regularPathFn x y w ∈ M)
    (a : A) :
    regularPathFn x y (u ++ D k A a :: v) ∈ M := by
  rcases u.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
  · cases v with
    | nil =>
      have := h [] (by simp)
      convert M.sub_mem (hy a _ this) (hx a _ this) using 1
      funext γ
      simp [regularPathFn, oneForm_D, single_d]
    | cons c v =>
      convert M.sub_mem (hy a _ (h (c :: v) (by simp))) (h (a • c :: v) (by simp)) using 1
      funext γ
      simp [regularPathFn, oneForm_D, oneForm_smul, parts_head]
  · cases v with
    | nil =>
      convert M.sub_mem (h (u ++ [a • b]) (by simp)) (hx a _ (h (u ++ [b]) (by simp))) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_tail]
    | cons c v =>
      convert M.sub_mem (h (u ++ a • b :: c :: v) (by simp; omega))
        (h (u ++ b :: a • c :: v) (by simp; omega)) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_inner]
theorem regularPathFn_mem
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ)
    (h : ∀ w : List α, w.length ≤ n → regularPathFn x y (w.map ω) ∈ M)
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    regularPathFn x y l ∈ M := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = [] := by simpa using hl
    exact h [] hl
  | succ n ih =>
    suffices hs : ∀ w : List α, w.length + l.length ≤ n+1 →
        regularPathFn x y (w.map ω ++ l) ∈ M from hs [] (by simpa)
    clear hl
    induction l with
    | nil => intro w hw; simpa using h w hw
    | cons η v ihv =>
      intro w hw
      rw [List.length_cons] at hw
      induction η using spanning_diff_induction hω with
      | letter a => simpa using ihv (w ++ [a]) (by simp; omega)
      | exactForm a =>
        refine shorter_exact M hx hy _ _ (fun w' h' => ih
          (fun z hz => h z (Nat.le_succ_of_le hz)) w' ?_) a
        rw [List.length_map] at h'
        omega
      | add a b ha hb =>
        convert M.add_mem ha hb using 1
        funext
        simp [regularPathFn, iteratedIntegral_add]
      | smul c a ha =>
        convert hx (algebraMap k A c) _ ha using 1
        funext
        simp [regularPathFn, iteratedIntegral_smul, map_smulₛₗ]
theorem iteratedIntegral_reduction
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ) [Fintype (Word α n)]
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    ∃ c : Word α n → k, ∀ γ : πpath x y,
      iteratedIntegral γ (l.map (oneForm ι)) =
        ∑ w, ι (c w) * holonomy (.fin n) (fun a => oneForm ι (ω a)) γ w := by
  let H := holonomy (x := x) (y := y) (.fin n) (fun a => oneForm ι (ω a))
  let := ι.toAlgebra
  let g : (Word α n → k) →ₗ[k] (πpath x y → ℂ) :=
    { toFun := fun c γ => ∑ w, c w • H γ w
      map_add' := fun _ _ => by funext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by funext; simp [Finset.smul_sum, mul_smul] }
  let M := (LinearMap.range g).toAddSubgroup
  have S (c : ℂ) (hc : c ∈ Set.range ι) : ∀ z ∈ M, c • z ∈ M := by
    obtain ⟨c, rfl⟩ := hc
    exact fun z hz => (LinearMap.range g).smul_mem c hz
  have : regularPathFn x y l ∈ M := by
    refine regularPathFn_mem M (fun a => S _ (hx a)) (fun a => S _ (hy a)) hω n ?_ l hl
    intro w hw
    classical
    refine ⟨fun v => if v = ⟨w, hw⟩ then 1 else 0, ?_⟩
    funext
    simp [g, ite_smul, H, holonomy_apply, regularPathFn, Function.comp_def]
  obtain ⟨c, h⟩ := this
  exact ⟨c, fun γ => congrFun h.symm γ⟩
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.Shift ===
section
section
open Matrix
namespace OAI.NumberTheory.Transcendence
variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}
public def ShiftGE [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j < a → M i j = 0
public def ShiftHomog [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Prop :=
  ∀ ⦃i j⦄, d i - e j ≠ a → M i j = 0
public def shiftPart [Zero R] (d : m → ℤ) (e : n → ℤ) (a : ℤ) (M : Matrix m n R) : Matrix m n R :=
  .of fun i j => if d i - e j = a then M i j else 0
theorem ShiftHomog.ge [Zero R] (h : ShiftHomog d e a M) : ShiftGE d e a M :=
  fun _ _ hij => h hij.ne
theorem ShiftGE.down [Zero R] (h : ShiftGE d e a M) (hle : b ≤ a) :
    ShiftGE d e b M := fun _ _ hij => h (hij.trans_le hle)
namespace ShiftGE
protected theorem zero [Zero R] : ShiftGE d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl
theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]
theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftGE d e a M) (h' : ShiftGE d e a M') : ShiftGE d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]
theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftGE d e a M) (s : S) : ShiftGE d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]
theorem map' [Zero R] [Zero S] (h : ShiftGE d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftGE d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]
theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    ShiftGE d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k < a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]
protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f 0 N) :
    ShiftGE d f a (M*N) := add_zero a ▸ h.mul h'
protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e 0 M) (h' : ShiftGE e f b N) :
    ShiftGE d f b (M*N) := zero_add b ▸ h.mul h'
end ShiftGE
namespace ShiftHomog
protected theorem zero [Zero R] : ShiftHomog d e a (0 : Matrix m n R) :=
  fun _ _ _ => rfl
theorem add [AddZeroClass R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M + M') :=
  fun _ _ hij => by rw [Matrix.add_apply, h hij, h' hij, zero_add]
theorem sub [AddGroup R] {M' : Matrix m n R}
    (h : ShiftHomog d e a M) (h' : ShiftHomog d e a M') : ShiftHomog d e a (M - M') :=
  fun _ _ hij => by rw [Matrix.sub_apply, h hij, h' hij, sub_self]
theorem smul [Zero R] [SMulZeroClass S R]
    (h : ShiftHomog d e a M) (s : S) : ShiftHomog d e a (s • M) :=
  fun _ _ hij => by rw [Matrix.smul_apply, h hij, smul_zero]
theorem map' [Zero R] [Zero S] (h : ShiftHomog d e a M) (g : R → S) (hg : g 0 = 0) :
    ShiftHomog d e a (M.map g) :=
  fun _ _ hij => by rw [Matrix.map_apply, h hij, hg]
theorem mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f (a+b) (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d i - e k ≠ a
  · rw [h hk, zero_mul]
  · rw [h' (i := k) (j := j) (by omega), mul_zero]
protected theorem mul_zero [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e a M) (h' : ShiftHomog e f 0 N) :
    ShiftHomog d f a (M*N) := add_zero a ▸ h.mul h'
protected theorem zero_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftHomog d e 0 M) (h' : ShiftHomog e f b N) :
    ShiftHomog d f b (M*N) := zero_add b ▸ h.mul h'
end ShiftHomog
theorem shiftPart_apply [Zero R] (i) (j) :
    shiftPart d e a M i j = if d i - e j = a then M i j else 0 := rfl
theorem shiftHomog_shiftPart [Zero R] :
    ShiftHomog d e a (shiftPart d e a M) := by
  intro i j hij
  rw [shiftPart_apply, if_neg hij]
theorem ShiftHomog.part_eq [Zero R] (h : ShiftHomog d e a M) :
    shiftPart d e a M = M := by
  ext i j
  rw [shiftPart_apply]
  split
  · rfl
  · exact (h ‹_›).symm
theorem ShiftGE.of_part_zero [Zero R] (h : ShiftGE d e a M)
    (hz : shiftPart d e a M = 0) : ShiftGE d e (a+1) M := by
  intro i j hij
  rcases (Int.lt_add_one_iff.mp hij).eq_or_lt with eq|lt'
  · simpa only [shiftPart_apply, if_pos eq, Matrix.zero_apply] using congr($hz i j)
  · exact h lt'
theorem ShiftGE.sub_part [AddGroup R] (h : ShiftGE d e a M) :
    ShiftGE d e (a+1) (M - shiftPart d e a M) :=
  (h.sub shiftHomog_shiftPart.ge).of_part_zero <| by
    ext i j
    simp only [shiftPart_apply, Matrix.sub_apply, Matrix.zero_apply]
    split <;> simp
theorem ShiftGE.part_zero [Zero R] (h : ShiftGE d e b M) (hab : a < b) :
    shiftPart d e a M = 0 := by
  ext i j
  rw [shiftPart_apply]
  split
  · exact h (by omega)
  · rfl
theorem ShiftGE.part_mul [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : ShiftGE d e a M) (h' : ShiftGE e f b N) :
    shiftPart d f (a+b) (M*N) = shiftPart d e a M * shiftPart e f b N := by
  ext i j
  rw [shiftPart_apply]
  split
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [shiftPart_apply, shiftPart_apply]
    rcases lt_trichotomy (d i - e k) a with hlt|heq|hgt
    · rw [if_neg hlt.ne, h hlt, zero_mul, zero_mul]
    · rw [if_pos heq, if_pos (by omega)]
    · rw [if_neg hgt.ne', h' (i := k) (j := j) (by omega), mul_zero, zero_mul]
  · exact ((shiftHomog_shiftPart.mul shiftHomog_shiftPart) ‹_›).symm
protected theorem ShiftHomog.diagonal [DecidableEq m] [Zero R] (d : m → ℤ) (v : m → R) :
    ShiftHomog d d 0 (diagonal v) :=
  fun i j hij => diagonal_apply_ne _ (by rintro rfl; simp at hij)
protected theorem ShiftHomog.one [DecidableEq m] [Zero R] [One R] :
    ShiftHomog d d 0 (1 : Matrix m m R) :=
  ShiftHomog.diagonal _ _
protected theorem ShiftGE.one [DecidableEq m] [Zero R] [One R] :
    ShiftGE d d 0 (1 : Matrix m m R) := ShiftHomog.one.ge
@[simp]
theorem shiftPart_zero_one [DecidableEq m] [Zero R] [One R] :
    shiftPart d d 0 (1 : Matrix m m R) = 1 := ShiftHomog.one.part_eq
section
variable [DecidableEq m] [Fintype m] {A : Matrix m m R}
theorem ShiftGE.pow [Semiring R] (h : ShiftGE d d a A) (k : ℕ) :
    ShiftGE d d (k * a) (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact .one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h
theorem ShiftGE.isNilpotent [Semiring R] (h : ShiftGE d d 1 A) :
    IsNilpotent A := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : m × m => d ij.1 - d ij.2)).bddAbove
  refine ⟨b.toNat + 1, ?_⟩
  ext i j
  exact h.pow _ (lt_of_le_of_lt (hb (Set.mem_range_self (i,j))) (by simp))
end
theorem shiftGE_zero_iff [Zero R] (A : Matrix m m R) :
    ShiftGE d d 0 A ↔ A.BlockTriangular (fun i => OrderDual.toDual (d i)) := by
  constructor
  · exact fun h i j hij => h (sub_neg.mpr hij)
  · exact fun h i j hij => h (show d i < d j from sub_neg.mp hij)
protected theorem ShiftGE.inv [DecidableEq m] [Fintype m] [CommRing R] {A : GL m R}
    (h : ShiftGE d d 0 A.val) : ShiftGE d d 0 (A⁻¹).val := by
  let := A.invertible
  rw [Matrix.GeneralLinearGroup.coe_inv, shiftGE_zero_iff]
  exact blockTriangular_inv_of_blockTriangular ((shiftGE_zero_iff _).mp h)
public def gradeUnit [DecidableEq m] [Fintype m] [CommRing R]
    (d : m → ℤ) : Rˣ →* GL m R where
  toFun x :=
    { val := diagonal (fun i => (x ^ d i).val)
      inv := diagonal (fun i => ((x ^ d i)⁻¹).val)
      val_inv := by rw [diagonal_mul_diagonal]; simp
      inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := by
    apply Units.ext
    change diagonal _ = 1
    simp
  map_mul' x y := by
    apply Units.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    simp [mul_zpow]
theorem gradeUnit_val [DecidableEq m] [Fintype m] [CommRing R]
    (x : Rˣ) : (gradeUnit d x).val = diagonal (fun i => (x ^ d i).val) := rfl
public def TriDeg [DecidableEq m] [Field R]
    (d : m → ℤ) (x : R) (A : Matrix m m R) : Prop :=
  ∀ i j, d i ≤ d j → A i j = if i = j then x ^ d i else 0
namespace TriDeg
variable [DecidableEq m] [Field R] {A B : Matrix m m R} {x y : R}
theorem ge (h : TriDeg d x A) : ShiftGE d d 0 A := by
  intro i j hij
  rw [h i j (by omega), if_neg]
  rintro rfl
  omega
theorem part (h : TriDeg d x A) :
    shiftPart d d 0 A = diagonal (fun i => x ^ d i) := by
  ext i j
  rw [shiftPart_apply, diagonal_apply]
  split
  · exact h i j (by omega)
  · rw [if_neg]; rintro rfl; omega
theorem mk (h : ShiftGE d d 0 A)
    (p : shiftPart d d 0 A = diagonal (fun i => x ^ d i)) : TriDeg d x A := by
  intro i j hij
  rcases hij.eq_or_lt with hij|hij
  · simpa only [shiftPart_apply, if_pos (sub_eq_zero.mpr hij), diagonal_apply] using
      congr($p i j)
  · rw [if_neg (ne_of_apply_ne _ hij.ne)]
    exact h (sub_neg.mpr hij)
theorem map [Field S] (h : TriDeg d x A) (σ : R →+* S) :
    TriDeg d (σ x) (A.map σ) := by
  intro i j hij
  rw [Matrix.map_apply, h i j hij, apply_ite σ, map_zero, map_zpow₀]
protected theorem one : TriDeg d 1 (1 : Matrix m m R) :=
  fun i j _ => by simp [Matrix.one_apply]
protected theorem diagonal : TriDeg d x (diagonal (fun i => x ^ d i)) :=
  fun _ _ _ => diagonal_apply ..
theorem sub_one (h : TriDeg d 1 A) : ShiftGE d d 1 (A - 1) := by
  simpa [h.part] using h.ge.sub_part
variable [Fintype m]
theorem grade (x : Rˣ) : TriDeg d x.val (gradeUnit d x).val := by
  rw [gradeUnit_val]
  simp_rw [Units.val_zpow_eq_zpow_val]
  exact .diagonal
theorem part_val {x : Rˣ} (h : TriDeg d x.val A) :
    shiftPart d d 0 A = (gradeUnit d x).val := by
  rw [h.part, gradeUnit_val]
  simp
theorem mul (h : TriDeg d x A) (h' : TriDeg d y B) : TriDeg d (x*y) (A*B) := by
  refine mk (h.ge.mul_zero h'.ge) ?_
  have hp := h.ge.part_mul h'.ge
  rw [add_zero] at hp
  rw [hp, h.part, h'.part, diagonal_mul_diagonal]
  simp [mul_zpow]
theorem isNilpotent_sub_one (h : TriDeg d 1 A) : IsNilpotent (A - 1) :=
  h.sub_one.isNilpotent
theorem isUnit (h : TriDeg d x A) (hx : x ≠ 0) : IsUnit A := by
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A at h
  have hm := (grade u⁻¹).mul h
  rw [Units.inv_mul] at hm
  have hunit := hm.isNilpotent_sub_one.isUnit_one_add
  rw [add_sub_cancel] at hunit
  simpa using (gradeUnit d u⁻¹)⁻¹.isUnit.mul hunit
protected theorem inv {A : GL m R} (h : TriDeg d x A.val) (hx : x ≠ 0) :
    TriDeg d (x⁻¹) (A⁻¹).val := by
  refine mk h.ge.inv ?_
  let u : Rˣ := Units.mk0 x hx
  change TriDeg d u.val A.val at h
  have hp := h.ge.part_mul h.ge.inv
  rw [add_zero, Units.mul_inv, shiftPart_zero_one, h.part_val] at hp
  have he := congrArg ((gradeUnit d u)⁻¹.val * ·) hp
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one, ← map_inv] at he
  rw [← he, gradeUnit_val]
  simp [u]
end TriDeg
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TatePeriod ===
section
section
noncomputable section
open scoped ComplexConjugate
namespace OAI.NumberTheory.Transcendence
public def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I
@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
public def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero
@[simp]
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl
@[simp]
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]
@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs ===
section
section
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace OAI.NumberTheory.Transcendence.MixedTate
public structure TMatrix (n : Type) [DecidableEq n] [Fintype n] where
  deg : n → ℤ
  P : GL n ℂ
  triangular : TriDeg deg tatePeriod P.val
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext : ∀ {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.MixedTate.TMatrix n}, Eq.{1} x.deg y.deg → Eq.{1} x.P y.P → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext_iff : ∀ {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.MixedTate.TMatrix n}, Eq.{1} x y ↔ Eq.{1} x.deg y.deg ∧ Eq.{1} x.P y.P := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.ext _h0 _h1⟩
namespace TMatrix
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public def ofMatrix (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) : TMatrix n :=
  ⟨d, (h.isUnit tatePeriod_ne_zero).unit, h⟩
@[simp]
lemma ofMatrix_deg (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).deg = d := rfl
@[simp]
lemma ofMatrix_val (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) :
    (ofMatrix d M h).P.val = M := rfl
variable (p : TMatrix n)
lemma triangular_inv : TriDeg p.deg (tatePeriod⁻¹) (p.P⁻¹).val :=
  p.triangular.inv tatePeriod_ne_zero
public def unip : Matrix n n ℂ := (gradeUnit p.deg tatePeriodUnit⁻¹).val * p.P.val
lemma triDeg_unip : TriDeg p.deg 1 p.unip := by
  simpa [unip] using (TriDeg.grade tatePeriodUnit⁻¹).mul p.triangular
lemma unip_apply (i j) : p.unip i j = p.P i j / tatePeriod ^ p.deg i := by
  rw [unip, gradeUnit_val, diagonal_mul]
  simp [div_eq_inv_mul]
public def sv : Matrix n n ℂ :=
  p.P.val * (p.P⁻¹).val.map (starRingEnd ℂ) * (gradeUnit p.deg (-1)).val
lemma triDeg_sv : TriDeg p.deg 1 p.sv := by
  simpa [sv] using
    (p.triangular.mul (p.triangular_inv.map (starRingEnd ℂ))).mul (TriDeg.grade (-1))
lemma sv_nilpotent : IsNilpotent (p.sv - 1) :=
  p.triDeg_sv.isNilpotent_sub_one
public def twist (k : ℤ) : TMatrix n :=
  ofMatrix (fun i => p.deg i + k) ((tatePeriod ^ k) • p.P.val) <| by
    intro i j hij
    rw [Matrix.smul_apply, p.triangular i j (by dsimp at hij; omega)]
    split
    · rw [smul_eq_mul, mul_comm, zpow_add₀ tatePeriod_ne_zero]
    · rw [smul_zero]
@[simp]
lemma twist_deg (k : ℤ) (i : n) : (p.twist k).deg i = p.deg i + k := rfl
@[simp]
lemma twist_val (k : ℤ) : (p.twist k).P.val = (tatePeriod ^ k) • p.P.val := rfl
@[simp]
lemma twist_unip (k : ℤ) : (p.twist k).unip = p.unip := by
  ext i j
  rw [unip_apply, unip_apply, twist_val, Matrix.smul_apply, smul_eq_mul, twist_deg,
    add_comm, zpow_add₀ tatePeriod_ne_zero, mul_div_mul_left]
  exact zpow_ne_zero _ tatePeriod_ne_zero
lemma twist_val_inv (k : ℤ) :
    ((p.twist k).P⁻¹).val = (tatePeriod ^ k)⁻¹ • (p.P⁻¹).val := by
  rw [← one_mul ((p.twist k).P⁻¹).val]
  have h : ((tatePeriod ^ k)⁻¹ • (p.P⁻¹).val) * (p.twist k).P.val = 1 := by
    rw [twist_val, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀
      (zpow_ne_zero _ tatePeriod_ne_zero), one_smul, Units.inv_mul]
  rw [← h, mul_assoc, Units.mul_inv, mul_one]
@[simp]
lemma twist_sv (k : ℤ) : (p.twist k).sv = p.sv := by
  have grade : (gradeUnit (p.twist k).deg (-1:ℂˣ)).val =
      ((-1 : ℂ) ^ k) • (gradeUnit p.deg (-1)).val := by
    rw [gradeUnit_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (neg_ne_zero.mpr one_ne_zero : (-1:ℂ) ≠ 0), mul_comm]
  rw [sv, sv, twist_val, twist_val_inv, grade,
    Matrix.map_smulₛₗ _ (starRingEnd ℂ) _ (fun _ => map_mul _ _ _),
    map_inv₀, map_zpow₀, conj_tatePeriod,
    mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    smul_smul, ← mul_zpow, neg_one_mul, smul_smul, mul_inv_cancel₀, one_smul]
  exact zpow_ne_zero _ (neg_ne_zero.mpr tatePeriod_ne_zero)
lemma sv_intertwine (q : TMatrix m) (f fB : Matrix m n ℂ)
    (deg : ShiftHomog q.deg p.deg 0 f)
    (period : f * p.P.val = q.P.val * fB)
    (real : f.map (starRingEnd ℂ) = f)
    (realB : fB.map (starRingEnd ℂ) = fB) :
    f * p.sv = q.sv * f := by
  have hi : fB * (p.P⁻¹).val = (q.P⁻¹).val * f := by
    have := congrArg (fun x : Matrix m n ℂ => (q.P⁻¹).val * x * (p.P⁻¹).val) period.symm
    rw [← Matrix.mul_assoc _ _ fB, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    exact this
  have hi' := congrArg (fun x : Matrix m n ℂ => x.map (starRingEnd ℂ)) hi
  rw [Matrix.map_mul, Matrix.map_mul, real, realB] at hi'
  have hg : f * (gradeUnit p.deg (-1:ℂˣ)).val = ((gradeUnit q.deg (-1:ℂˣ)).val : Matrix m m ℂ) * f := by
    ext i j
    rw [gradeUnit_val, gradeUnit_val, diagonal_mul, mul_diagonal]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [deg hij, zero_mul, mul_zero]
  rw [sv, sv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, period, Matrix.mul_assoc _ fB, hi']
  simp_rw [Matrix.mul_assoc]
  rw [hg]
public def step (d : ℕ) (z : ℂ) : TMatrix (Fin 2) :=
  ofMatrix ![(d:ℤ)+1, 0] !![tatePeriod ^ (d+1), z; 0, 1] <| by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_zero,
      cons_val_one] at hij
    · simp [zpow_add₀ tatePeriod_ne_zero, pow_succ]
    · omega
    · rfl
    · simp
lemma step_deg (d : ℕ) (z : ℂ) : (step d z).deg = ![(d:ℤ)+1, 0] := rfl
lemma step_P (d : ℕ) (z : ℂ) :
    (step d z).P.val = !![tatePeriod ^ (d+1), z; 0, 1] := rfl
end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Punctured ===
section
section
noncomputable section
open Set Filter Path.Homotopic.Quotient
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves
namespace πpath
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}
protected theorem ind {motive : πpath x y → Prop}
    (mk : (p : Path x y) → motive (mk p)) (p : πpath x y) : motive p :=
  Path.Homotopic.Quotient.ind mk p
@[simp] lemma symm_refl (x : X) : (refl x).symm = refl x := rfl
@[simp] lemma symm_symm (p : πpath x y) : p.symm.symm = p := by
  induction p using πpath.ind with
  | mk p => exact congrArg mk p.symm_symm
@[simp] lemma symm_of_trans (p : πpath x y) (q : πpath y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (Path.trans_symm p q)
@[simp] lemma trans_symm_trans (p : πpath x y) (q : πpath x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]
@[simp] lemma symm_trans_trans (p : πpath x y) (q : πpath y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]
@[simp] lemma map_refl (x : X) (f : C(X,Y)) :
    (refl x).map f = refl (f x) := rfl
@[simp] lemma map_symm (p : πpath x y) (f : C(X,Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using πpath.ind with
  | mk p => rfl
@[simp] lemma map_trans (p : πpath x y) (q : πpath y z) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)
@[simp] lemma map_id (p : πpath x y) :
    p.map (.id X) = p := by
  induction p using πpath.ind with
  | mk p => rfl
lemma cast_trans {x' y' z' : X} (p : πpath x y) (q : πpath y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst x' y' z'; simp
lemma cast_symm {x' y' : X} (p : πpath x y) (hx : x' = x) (hy : y' = y) :
    p.symm.cast hy hx = (p.cast hx hy).symm := by
  subst x' y'; simp
lemma trans_left_cancel (p : πpath x y) {q₁ q₂ : πpath y z}
    (h : p.trans q₁ = p.trans q₂) : q₁ = q₂ := by
  simpa using congrArg p.symm.trans h
lemma trans_right_cancel {p₁ p₂ : πpath x y} (q : πpath y z)
    (h : p₁.trans q = p₂.trans q) : p₁ = p₂ := by
  simpa using congrArg (·.trans q.symm) h
end πpath
section segments
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}
lemma πpath.eq_of_segment {x y : s} (p q : Path x y)
    (h : ∀ b, segment ℝ (p b : E) (q b : E) ⊆ s) : mk p = mk q := by
  let f (a b : unitInterval) : E := Path.segment (p b : E) (q b : E) a
  have hf (a b) : f a b ∈ s := by
    apply h b
    rw [← Path.range_segment]
    exact mem_range_self (f := Path.segment _ _) a
  apply eq.mpr
  refine ⟨{
    toFun := fun (a,b) => ⟨f a b, hf a b⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · exact Continuous.subtype_mk (by
      simp only [f, Path.segment_apply, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (p.continuous.subtype_val.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (q.continuous.subtype_val.comp continuous_snd))) _
  · intro b
    apply Subtype.ext
    exact Path.source _
  · intro b
    apply Subtype.ext
    exact Path.target _
  · intro a b hb
    change b = 0 ∨ b = 1 at hb
    rcases hb with hb | hb <;> simp [hb, f]
lemma πpath.eq_of_convex {x y : s} {p q : Path x y}
    (ht : Convex ℝ t) (hts : t ⊆ s)
    (hp : ∀ b, (p b : E) ∈ t)
    (hq : ∀ b, (q b : E) ∈ t) : mk p = mk q :=
  πpath.eq_of_segment p q fun b => (ht.segment_subset (hp b) (hq b)).trans hts
lemma πpath.allEq_of_convex {x y : s} (hs : Convex ℝ s)
    (p q : πpath x y) : p = q := by
  induction p using πpath.ind with | mk p =>
    induction q using πpath.ind with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)
public def segPathRep (x y : s) (h : segment ℝ (x : E) y ⊆ s) : Path x y where
  toFun b := ⟨Path.segment (x : E) y b, h (Path.range_segment (x : E) y ▸ mem_range_self b)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)
public def segPath (x y : s) (h : segment ℝ (x : E) y ⊆ s) : πpath x y :=
  mk (segPathRep x y h)
variable {x y z : s}
lemma segPathRep_apply (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) = Path.segment (x : E) y b := rfl
lemma segPathRep_mem (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) ∈ segment ℝ (x : E) y := by
  rw [segPathRep_apply, ← Path.range_segment]
  exact mem_range_self b
@[simp] lemma segPath_refl (x : s) (h : segment ℝ (x : E) x ⊆ s) :
    segPath x x h = refl x := by
  apply congrArg mk
  ext b
  rw [segPathRep_apply, Path.segment_same]
  rfl
lemma segPath_symm (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]) := by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x : E) y)
lemma segPath_inclusion (hst : s ⊆ t) (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).map (.inclusion hst) = segPath _ _ (by exact h.trans hst) := rfl
lemma segPath_trans (ht : Convex ℝ t) (hts : t ⊆ s)
    (hx : (x : E) ∈ t) (hy : (y : E) ∈ t) (hz : (z : E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts) := by
  let X : t := ⟨x, hx⟩
  let Y : t := ⟨y, hy⟩
  let Z : t := ⟨z, hz⟩
  let p := segPath X Y (ht.segment_subset hx hy)
  let q := segPath Y Z (ht.segment_subset hy hz)
  let r := segPath X Z (ht.segment_subset hx hz)
  let i := ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans, πpath.allEq_of_convex ht (p.trans q) r]
lemma segPath_cast (h : segment ℝ (x : E) y ⊆ s) {x' y' : s}
    (hx : x' = x) (hy : y' = y) :
    (segPath x y h).cast hx hy = segPath x' y' (by rwa [hx,hy]) := by
  subst x' y'; simp
lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩
lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub
lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)
end segments
variable (A : Finset ℂ)
lemma isPathConnected_U : IsPathConnected (U A) :=
  A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
public instance U_pathConnectedSpace : PathConnectedSpace (U A) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_U A)
public instance U_locPathConnectedSpace : LocallyPathConnectedSpace (U A) :=
  (isOpen_U A).locallyPathConnectedSpace
open Classical in
public def toU (z : ℂ) : U A :=
  if h : z ∈ U A then ⟨z, h⟩ else Classical.ofNonempty
variable {A}
lemma toU_of_mem {z : ℂ} (h : z ∈ U A) : toU A z = ⟨z, h⟩ := dif_pos h
lemma coe_toU {z : ℂ} (h : z ∈ U A) : (toU A z : ℂ) = z := by rw [toU_of_mem h]
@[simp] lemma toU_coe (x : U A) : toU A x = x := toU_of_mem x.prop
lemma map_coe_nhds_U (x : U A) :
    map (fun y : U A => (y : ℂ)) (𝓝 x) = 𝓝 (x : ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)
lemma map_toU_nhds (x : U A) :
    map (toU A) (𝓝 (x : ℂ)) = 𝓝 x := by
  rw [← map_coe_nhds_U, map_map]
  simp [Function.comp_def]
lemma tendsto_toU (x : U A) : Tendsto (toU A) (𝓝 (x : ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le
lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU
private def fallbackLeg (x : U A) : πpath (toU A 0) x :=
  mk (PathConnectedSpace.somePath _ _)
open Classical in
public def direct (x y : U A) : πpath x y :=
  if h : segment ℝ (x : ℂ) y ⊆ U A then segPath x y h
  else (fallbackLeg x).symm.trans (fallbackLeg y)
variable {x y z : U A}
lemma direct_eq (h : segment ℝ (x : ℂ) y ⊆ U A) :
    direct x y = segPath x y h := dif_pos h
@[simp] lemma direct_refl (x : U A) : direct x x = refl x := by
  rw [direct_eq, segPath_refl]
  rw [segment_same]
  exact singleton_subset_iff.mpr x.prop
lemma direct_symm (x y : U A) : (direct x y).symm = direct y x := by
  by_cases h : segment ℝ (x : ℂ) y ⊆ U A
  · rw [direct_eq h, direct_eq (by rwa [segment_symm]), segPath_symm]
  · unfold direct
    rw [dif_neg h, dif_neg (by rwa [segment_symm])]
    simp
lemma direct_trans {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    (hx : (x : ℂ) ∈ s) (hy : (y : ℂ) ∈ s) (hz : (z : ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z := by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz
lemma direct_inclusion {B : Finset ℂ} (hAB : U A ⊆ U B)
    (h : segment ℝ (x : ℂ) y ⊆ U A) :
    (direct x y).map (.inclusion hAB) = direct _ _ := by
  rw [direct_eq h, direct_eq (by exact h.trans hAB)]
  exact segPath_inclusion hAB h
lemma direct_cast {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    (direct x y).cast hx hy = direct x' y' := by subst x' y'; simp
lemma eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {p : Path x y} (hp : ∀ b, (p b : ℂ) ∈ s) : mk p = direct x y := by
  have hx : (x : ℂ) ∈ s := p.source ▸ hp 0
  have hy : (y : ℂ) ∈ s := p.target ▸ hp 1
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU)]
  exact πpath.eq_of_convex hs hsU hp
    fun b => hs.segment_subset hx hy (segPathRep_mem _ b)
lemma map_inclusion_eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {a b : s} (p : πpath a b) : p.map (.inclusion hsU) = direct _ _ := by
  induction p using πpath.ind with
  | mk p =>
    rw [← mk_map]
    exact eq_direct hs hsU (fun t => (p t).prop)
lemma eventually_segment_subset_U (x : U A) :
    ∀ᶠ y : U A in 𝓝 x, segment ℝ (x : ℂ) y ⊆ U A :=
  continuous_subtype_val.continuousAt.eventually <|
    eventually_segment_subset (isOpen_U A)
      (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop)
lemma eventually_direct_trans (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz
lemma eventually_direct_trans_left (h : segment ℝ (y : ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hy, hz⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz
lemma eventually_direct_square (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ p in 𝓝 (x,y), (direct x y).trans (direct y p.2) =
      (direct x p.1).trans (direct p.1 p.2) := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  have ho' := ho.preimage (continuous_subtype_val (p := (· ∈ U A)))
  exact ((ho'.prod ho').eventually_mem (x := (x,y)) ⟨hx,hy⟩).mono fun p hp =>
    (direct_trans hc hsub hx hy hp.2).trans (direct_trans hc hsub hx hp.1 hp.2).symm
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.PathMatrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set
variable {α : Type} (p : α ↪ ℂ)
public def poleDomain : Set ℂ := (Set.range p)ᶜ
theorem mem_poleDomain (z : ℂ) :
    z ∈ poleDomain p ↔ ∀ a, z ≠ p a := by
  simp [poleDomain, eq_comm]
theorem ne_pole (z : poleDomain p) (a) : (z : ℂ) ≠ p a :=
  (mem_poleDomain ..).mp z.prop a
theorem poleDomain_open [Finite α] : IsOpen (poleDomain p) :=
  (Set.finite_range _).isClosed.isOpen_compl
public instance [Finite α] : IsAnalyticCurve (poleDomain p) :=
  .of_isOpen (poleDomain_open p)
public instance [Finite α] : PathConnectedSpace (poleDomain p) := by
  let S := (Set.finite_range p).toFinset
  have : poleDomain p = U S := by simp [poleDomain, U, S]
  rw [this]
  infer_instance
public def poleForm (a : α) : OneForm (poleDomain p) :=
  OneForm.ofFun (fun z => ((z : ℂ) - p a)⁻¹) Subtype.val
    (fun _ => (regAt_subtype_val.sub regAt_const).inv (sub_ne_zero.mpr (ne_pole _ _ _)))
    (fun _ => regAt_subtype_val)
theorem poleForm_eval (a : α) {f : ℂ → poleDomain p} {z}
    (hf : HolAt f z) :
    (poleForm p a).eval f z =
      deriv (fun t => (f t : ℂ)) z / ((f z : ℂ) - p a) := by
  rw [poleForm, OneForm.ofFun, OneForm.mul_eval, OneForm.d_eval _ _ hf,
    div_eq_inv_mul]
  rfl
public abbrev poleHolonomy {x y : poleDomain p} (b : Bound) (γ : πpath x y) : Series ℂ α b :=
  holonomy b (poleForm p) γ
public def ordinaryRat (x y : poleDomain p) (n : ℕ) : Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (Set.range (fun γ : πpath x y => poleHolonomy p (.fin n) γ))
theorem poleHolonomy_mem {x y : poleDomain p} (n : ℕ) (γ : πpath x y) :
    poleHolonomy p (.fin n) γ ∈ ordinaryRat p x y n :=
  Submodule.subset_span ⟨γ, rfl⟩
section
open MixedTate Matrix
variable [DecidableEq α] [Finite α] {n : ℕ}
public def wordColumn (P : TMatrix (Word α n)) (j : Word α n) : TWords ℂ α n :=
  ⟨fun w => P.P w j⟩
theorem wordColumn_coeff (P : TMatrix (Word α n)) (j w : Word α n) :
    wordColumn P j w = P.P w j :=
  (Series.coeff_eq _ w).symm
public structure IsWordMatrix (V : Submodule ℚ (TWords ℂ α n)) (P : TMatrix (Word α n)) : Prop where
  deg (w : Word α n) : P.deg w = w.val.length
  span : Submodule.span ℚ (Set.range (wordColumn P)) = V
public abbrev IsPathMatrix (x y : poleDomain p) (n : ℕ) (P : TMatrix (Word α n)) : Prop :=
  IsWordMatrix (ordinaryRat p x y n) P
namespace IsWordMatrix
variable {V : Submodule ℚ (TWords ℂ α n)} {P : TMatrix (Word α n)}
theorem column_mem (h : IsWordMatrix V P) (i) : wordColumn P i ∈ V :=
  h.span ▸ Submodule.subset_span ⟨i, rfl⟩
theorem coeff_sum (P : TMatrix (Word α n)) (c : Word α n → ℚ) :
    (∑ i, c i • wordColumn P i).coeff =
      P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  funext w
  rw [Series.coeff_eq]
  simp only [Series.sum_apply, Series.smul_apply, wordColumn_coeff,
    Matrix.mulVec, dotProduct, Rat.smul_def, mul_comm]
theorem mem_iff (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∃ c : Word α n → ℚ, v.coeff = P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  rw [← h.span, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [← coeff_sum, Series.coeff_injective.eq_iff, eq_comm]
theorem mem_iff' (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∀ i, ((P.P⁻¹).val *ᵥ v.coeff) i ∈ Set.range (fun c : ℚ => (c : ℂ)) := by
  rw [h.mem_iff]
  constructor
  · rintro ⟨c, e⟩ i
    rw [e, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact ⟨_, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    rw [funext hc, mulVec_mulVec, Units.mul_inv, one_mulVec]
end IsWordMatrix
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.PathBasis ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Path.Homotopic.Quotient Series
public structure PathBasis (C : Type*) [TopologicalSpace C] (α : Type*) where
  equiv {x y : C} : πpath x y ≃ FreeGroup α
  equiv_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    equiv (p.trans q) = equiv q * equiv p
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.ext.{_w0,_w1} : ∀ {C : Type _w0} {inst : TopologicalSpace.{_w0} C} {α : Type _w1} {x y : OAI.NumberTheory.Transcendence.Curves.PathBasis.{_w0, _w1} C α}, Eq.{max (_w0 + 1) (_w1 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_w0, _w1} C inst α x) (@OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_w0, _w1} C inst α y) → Eq.{max (_w0 + 1) (_w1 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.ext_iff.{_w0,_w1} : ∀ {C : Type _w0} {inst : TopologicalSpace.{_w0} C} {α : Type _w1} {x y : OAI.NumberTheory.Transcendence.Curves.PathBasis.{_w0, _w1} C α}, Eq.{max (_w0 + 1) (_w1 + 1)} x y ↔ Eq.{max (_w0 + 1) (_w1 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_w0, _w1} C inst α x) (@OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_w0, _w1} C inst α y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.ext; exact _h⟩
@[simp] theorem _mtSimp_45.{_w0,_w1} : ∀ {C : Type _w0} [inst : TopologicalSpace.{_w0} C] {α : Type _w1} (self : OAI.NumberTheory.Transcendence.Curves.PathBasis.{_w0, _w1} C α) {x y z : C} (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} x y) (q : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} y z), Eq.{_w1 + 1} ((OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_w0, _w1} self) (Path.Homotopic.Quotient.trans.{_w0} p q)) (HMul.hMul.{_w1, _w1, _w1} ((OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_w0, _w1} self) q) ((OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv.{_w0, _w1} self) p)) := @_root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_trans.{_w0,_w1}
variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}
namespace PathBasis
variable (b : PathBasis C α)
@[simp] theorem equiv_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.equiv (p.cast hx hy) = b.equiv p := by subst u v; simp
public def loops (x : C) : FundamentalGroup C x ≃* FreeGroup α where
  __ := b.equiv
  map_mul' p q := b.equiv_trans q p
theorem loops_apply (p : FundamentalGroup C x) :
    b.loops x p = b.equiv p := rfl
@[simp] theorem equiv_refl (x : C) : b.equiv (refl x) = 1 := map_one (b.loops x)
@[simp] theorem equiv_symm (p : πpath x y) :
    b.equiv p.symm = (b.equiv p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← equiv_trans, trans_symm, equiv_refl])
public def refPath (x y : C) : πpath x y := b.equiv.symm 1
@[simp] theorem equiv_refPath (x y : C) : b.equiv (b.refPath x y) = 1 :=
  b.equiv.apply_symm_apply _
@[simp] theorem refPath_self (x : C) : b.refPath x x = refl x :=
  b.equiv.injective (by simp)
@[simp] theorem refPath_symm (x y : C) : (b.refPath x y).symm = b.refPath y x :=
  b.equiv.injective (by simp)
@[simp] theorem refPath_trans (x y z : C) :
    (b.refPath x y).trans (b.refPath y z) = b.refPath x z :=
  b.equiv.injective (by simp)
include b in
theorem joined (x y : C) : Joined x y := by
  obtain ⟨p, _⟩ := mk_surjective (b.refPath x y)
  exact ⟨p⟩
public def gen (x : C) (i : α) : πpath x x := b.equiv.symm (FreeGroup.of i)
@[simp] theorem equiv_gen (x : C) (i : α) :
    b.equiv (b.gen x i) = FreeGroup.of i := b.equiv.apply_symm_apply _
theorem gen_change_point (x y : C) (i : α) :
    b.gen y i =
      (b.refPath y x).trans ((b.gen x i).trans (b.refPath x y)) :=
  b.equiv.injective (by simp)
theorem hom_ext {M : Type*} [Monoid M] {f g : FundamentalGroup C x →* M}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  let e := (b.loops x).symm
  have he : f.comp e.toMonoidHom = g.comp e.toMonoidHom := FreeGroup.ext_hom _ _ h
  exact MonoidHom.ext fun p => by
    obtain ⟨q, rfl⟩ := e.surjective p
    exact DFunLike.congr_fun he q
public def reindex (e : α ≃ β) : PathBasis C β where
  equiv := b.equiv.trans (FreeGroup.freeGroupCongr e).toEquiv
  equiv_trans p q := by
    change FreeGroup.freeGroupCongr e (b.equiv _) = _
    rw [equiv_trans, map_mul]
    rfl
theorem reindex_equiv (e : α ≃ β) (p : πpath x y) :
    (b.reindex e).equiv p = FreeGroup.freeGroupCongr e (b.equiv p) := rfl
@[simp] theorem reindex_refPath (e : α ≃ β) (x y : C) :
    (b.reindex e).refPath x y = b.refPath x y :=
  (b.reindex e).equiv.injective (by rw [equiv_refPath, reindex_equiv]; simp)
@[simp] theorem reindex_gen (e : α ≃ β) (x : C) (i : β) :
    (b.reindex e).gen x i = b.gen x (e.symm i) :=
  (b.reindex e).equiv.injective (by rw [equiv_gen, reindex_equiv]; simp)
public def toLoop (path : ∀ x : C, πpath a x) (x y : C) :
    πpath x y ≃ FundamentalGroup C a :=
  show πpath x y ≃ πpath a a from
  { toFun := fun p => (path x).trans (p.trans (path y).symm)
    invFun := fun q => (path x).symm.trans (q.trans (path y))
    left_inv := by intro; simp
    right_inv := by intro; simp }
section
variable (path : ∀ x : C, πpath a x) (e : FundamentalGroup C a ≃* FreeGroup α)
public def ofFundamentalGroup : PathBasis C α where
  equiv := (toLoop path _ _).trans e.toEquiv
  equiv_trans {x y z} p q := by
    change e ((path x).trans ((p.trans q).trans (path z).symm)) =
      e ((path y).trans (q.trans (path z).symm)) *
        e ((path x).trans (p.trans (path y).symm))
    rw [← map_mul, FundamentalGroup.mul_def]
    simp
theorem ofFundamentalGroup_equiv (p : πpath x y) :
    (ofFundamentalGroup path e).equiv p =
      e ((path x).trans (p.trans (path y).symm)) := rfl
theorem ofFundamentalGroup_refPath (x y : C) :
    (ofFundamentalGroup path e).refPath x y = (path x).symm.trans (path y) := by
  apply (ofFundamentalGroup path e).equiv.injective
  rw [equiv_refPath, ofFundamentalGroup_equiv]
  simp
  exact (map_one e).symm
theorem ofFundamentalGroup_loops (h : path a = refl a) :
    (ofFundamentalGroup path e).loops a = e := by
  ext p
  rw [loops_apply, ofFundamentalGroup_equiv, h]
  simp
theorem ofFundamentalGroup_gen (h : path a = refl a) (i : α) :
    (ofFundamentalGroup path e).gen a i = e.symm (FreeGroup.of i) :=
  congrArg (fun f => MulEquiv.symm f (FreeGroup.of i)) (ofFundamentalGroup_loops path e h)
end
theorem exists_ofFundamentalGroup [PathConnectedSpace C]
    (e : FundamentalGroup C a ≃* FreeGroup α) :
    ∃ b : PathBasis C α, b.loops a = e := by
  classical
  let p : ∀ x : C, πpath a x := fun x => .mk (PathConnectedSpace.somePath a x)
  exact ⟨ofFundamentalGroup (Function.update p a (refl a)) e,
    ofFundamentalGroup_loops _ _ (Function.update_self ..)⟩
end PathBasis
public structure PathSeries (C : Type*) [TopologicalSpace C] (R : Type*) [CommRing R]
    (β : Type*) (n : ℕ) where
  app {x y : C} : πpath x y → TWords R β n
  aug_app {x y : C} (p : πpath x y) : aug (app p) = 1
  app_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    app (p.trans q) = app q * app p
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.ext.{_w0,_w1,_w2} : ∀ {C : Type _w0} {inst : TopologicalSpace.{_w0} C} {R : Type _w1} {inst_1 : CommRing.{_w1} R} {β : Type _w2} {n : ℕ} {x y : OAI.NumberTheory.Transcendence.Curves.PathSeries.{_w0, _w1, _w2} C R β n}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_w0, _w1, _w2} C inst R inst_1 β n x) (@OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_w0, _w1, _w2} C inst R inst_1 β n y) → Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.ext_iff.{_w0,_w1,_w2} : ∀ {C : Type _w0} {inst : TopologicalSpace.{_w0} C} {R : Type _w1} {inst_1 : CommRing.{_w1} R} {β : Type _w2} {n : ℕ} {x y : OAI.NumberTheory.Transcendence.Curves.PathSeries.{_w0, _w1, _w2} C R β n}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_w0, _w1, _w2} C inst R inst_1 β n x) (@OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_w0, _w1, _w2} C inst R inst_1 β n y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.ext; exact _h⟩
@[simp] theorem _mtSimp_46.{_w0,_w1,_w2} : ∀ {C : Type _w0} [inst : TopologicalSpace.{_w0} C] {R : Type _w1} [inst_1 : CommRing.{_w1} R] {β : Type _w2} {n : ℕ} (self : OAI.NumberTheory.Transcendence.Curves.PathSeries.{_w0, _w1, _w2} C R β n) {x y z : C} (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} x y) (q : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} y z), Eq.{max (_w1 + 1) (_w2 + 1)} (OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_w0, _w1, _w2} self (Path.Homotopic.Quotient.trans.{_w0} p q)) (HMul.hMul.{max _w1 _w2, max _w1 _w2, max _w1 _w2} (OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_w0, _w1, _w2} self q) (OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_w0, _w1, _w2} self p)) := @_root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_trans.{_w0,_w1,_w2}
@[simp] theorem _mtSimp_47.{_w0,_w1,_w2} : ∀ {C : Type _w0} [inst : TopologicalSpace.{_w0} C] {R : Type _w1} [inst_1 : CommRing.{_w1} R] {β : Type _w2} {n : ℕ} (self : OAI.NumberTheory.Transcendence.Curves.PathSeries.{_w0, _w1, _w2} C R β n) {x y : C} (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} x y), Eq.{_w1 + 1} (OAI.NumberTheory.Transcendence.Curves.Series.aug.{_w2, _w1} (OAI.NumberTheory.Transcendence.Curves.PathSeries.app.{_w0, _w1, _w2} self p)) 1 := @_root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.aug_app.{_w0,_w1,_w2}
namespace PathSeries
variable [CommRing R] (s : PathSeries C R β n)
@[simp] theorem app_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    s.app (p.cast hx hy) = s.app p := by subst u v; simp
theorem isUnit_app (p : πpath x y) : IsUnit (s.app p) := isUnit_of_aug_one (s.aug_app p)
@[simp] theorem app_refl (x : C) : s.app (refl x) = 1 :=
  (s.isUnit_app (refl x)).mul_left_cancel (by rw [← app_trans, refl_trans, mul_one])
@[simp] theorem app_symm (p : πpath x y) :
    s.app p.symm = Ring.inverse (s.app p) :=
  (s.isUnit_app p).mul_left_cancel (by
    rw [Ring.mul_inverse_cancel _ (s.isUnit_app p), ← app_trans]
    simp)
public def loopHom (x : C) : FundamentalGroup C x →* TWords R β n where
  toFun := s.app
  map_one' := s.app_refl x
  map_mul' p q := s.app_trans q p
theorem loopHom_apply (p : FundamentalGroup C x) :
    s.loopHom x p = s.app p := rfl
public def pull (f : C(D,C)) : PathSeries D R β n where
  app p := s.app (p.map f)
  aug_app := by simp
  app_trans := by simp
@[simp] theorem pull_app (f : C(D,C)) {x y : D} (p : πpath x y) :
    (s.pull f).app p = s.app (p.map f) := rfl
end PathSeries
namespace Series
variable [CommRing R] {d : Bound}
public def magnusPrincipal (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* principal R α d :=
  FreeGroup.lift (fun i => ⟨1 + X i, by simp⟩)
public def magnus (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* Series R α d :=
  (principal R α d).subtype.comp (magnusPrincipal R d)
@[simp] theorem aug_magnus (g : FreeGroup α) :
    aug (magnus R d g) = 1 := aug_principal (magnusPrincipal R d g)
@[simp] theorem magnus_of (i : α) :
    magnus R d (FreeGroup.of i) = 1 + X i := by
  simp [magnus, magnusPrincipal]
@[simp] theorem trunc_magnus {c : Bound} (h : c ≤ d) (g : FreeGroup α) :
    trunc h (magnus R d g) = magnus R c g :=
  DFunLike.congr_fun (f := (trunc h).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g
@[simp] theorem map_magnus [CommRing S] (φ : R →+* S) (g : FreeGroup α) :
    map φ (magnus R d g) = magnus S d g :=
  DFunLike.congr_fun (f := (map φ).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g
end Series
namespace PathBasis
variable (b : PathBasis C α)
public def betti (R : Type*) [CommRing R] (n : ℕ) (p : πpath x y) : TWords R α n :=
  magnus R _ (b.equiv p)
variable [CommRing R]
@[simp] theorem betti_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.betti R n (p.cast hx hy) = b.betti R n p := by subst u v; simp
@[simp] theorem aug_betti (p : πpath x y) : aug (b.betti R n p) = 1 := aug_magnus _
@[simp] theorem betti_nil (p : πpath x y) : b.betti R n p [] = 1 :=
  (b.aug_betti (R := R) (n := n) p)
@[simp] theorem betti_refl (x : C) : b.betti R n (refl x) = 1 := by simp [betti]
@[simp] theorem betti_refPath (x y : C) : b.betti R n (b.refPath x y) = 1 := by simp [betti]
@[simp] theorem betti_gen (x : C) (i : α) : b.betti R n (b.gen x i) = 1 + X i := by simp [betti]
@[simp] theorem betti_trans (p : πpath x y) (q : πpath y z) :
    b.betti R n (p.trans q) = b.betti R n q * b.betti R n p := by simp [betti]
@[simp] theorem map_betti [CommRing S] (φ : R →+* S) (p : πpath x y) :
    Series.map φ (b.betti R n p) = b.betti S n p := map_magnus φ _
@[simp] theorem trunc_betti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : πpath x y) :
    trunc h (b.betti R n p) = b.betti R m p := trunc_magnus h _
public def bettiSeries (R : Type*) [CommRing R] (n : ℕ) : PathSeries C R α n where
  app := b.betti R n
  aug_app := b.aug_betti
  app_trans := b.betti_trans
@[simp] theorem bettiSeries_app (p : πpath x y) :
    (b.bettiSeries R n).app p = b.betti R n p := rfl
theorem isUnit_betti (p : πpath x y) : IsUnit (b.betti R n p) :=
  isUnit_of_aug_one (b.aug_betti p)
@[simp] theorem betti_symm (p : πpath x y) :
    b.betti R n p.symm = Ring.inverse (b.betti R n p) :=
  (b.bettiSeries R n).app_symm p
variable [Finite α]
theorem betti_induction (x y : C) ⦃R : Type*⦄ [CommRing R] {n : ℕ}
    {P : TWords R α n → Prop}
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (path : ∀ p : πpath x y, P (b.betti R n p))
    (f : TWords R α n) : P f := by
  refine Series.induction ?_ add smul ?_ f
  · simpa using smul 0 _ (path (b.refPath x y))
  · intro l hl
    clear hl
    suffices h : ∀ p : πpath x y, P (b.betti R n p * W l) by
      simpa using h (b.refPath x y)
    induction l with
    | nil => simpa
    | cons i l ih =>
      intro p
      have h := add _ _ (ih ((b.gen x i).trans p)) (smul (-1) _ (ih p))
      rw [betti_trans, betti_gen, mul_add, mul_one, add_mul, neg_one_smul,
          add_comm _ (_ * _ * _), add_assoc, add_neg_cancel, add_zero, mul_assoc,
          ← W_cons] at h
      exact h
theorem span_betti (x y : C) :
    Submodule.span R (Set.range (b.betti R n : πpath x y → _)) = ⊤ := by
  refine top_unique fun f hf => ?_
  clear hf
  induction f using b.betti_induction x y with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p, rfl⟩
theorem betti_ext (x y : C) {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TWords R α n →ₗ[R] M}
    (h : ∀ p : πpath x y, f (b.betti R n p) = g (b.betti R n p)) : f = g := by
  refine LinearMap.ext fun u => ?_
  induction u using b.betti_induction x y with
  | add _ _ i j => rw [map_add, map_add, i, j]
  | smul _ _ i => rw [map_smul, map_smul, i]
  | path p => exact h p
section
variable (s : PathSeries C R β n)
public def liftLoop (x : C) : TWords R α n →ₐ[R] TWords R β n :=
  Series.subst (fun i => s.app (b.gen x i) - 1) (by simp)
@[simp] theorem liftLoop_X (x : C) (i : α) :
    b.liftLoop s x (X i) = s.app (b.gen x i) - 1 := subst_X ..
@[simp] theorem liftLoop_betti (p : πpath x x) :
    b.liftLoop s x (b.betti R n p) = s.app p := by
  have h : (b.liftLoop s x).toMonoidHom.comp ((b.bettiSeries R n).loopHom x) =
      s.loopHom x := by
    apply b.hom_ext
    intro i
    change b.liftLoop s x (b.betti R n _) = s.app _
    simp
  exact DFunLike.congr_fun h p
public def lift (x y : C) : TWords R α n →ₗ[R] TWords R β n :=
  (LinearMap.mulLeft R (s.app (b.refPath x y))).comp (b.liftLoop s x).toLinearMap
theorem lift_apply (x y : C) (f : TWords R α n) :
    b.lift s x y f = s.app (b.refPath x y) * b.liftLoop s x f := rfl
theorem lift_self (x : C) :
    b.lift s x x = (b.liftLoop s x).toLinearMap :=
  LinearMap.ext fun _ => by simp [lift_apply]
@[simp] theorem lift_one (x y : C) :
    b.lift s x y 1 = s.app (b.refPath x y) := by simp [lift_apply]
@[simp] theorem lift_betti (p : πpath x y) :
    b.lift s x y (b.betti R n p) = s.app p := by
  have h : b.betti R n p = b.betti R n (p.trans (b.refPath y x)) := by simp
  rw [h, lift_apply, liftLoop_betti, ← s.app_trans]
  simp
theorem lift_mul (x y z : C) (f g : TWords R α n) :
    b.lift s x z (f * g) = b.lift s y z f * b.lift s x y g := by
  induction f using b.betti_induction y z with
  | add _ _ i j => rw [add_mul, map_add, i, j, map_add, add_mul]
  | smul _ _ i => rw [smul_mul_assoc, map_smul, i, map_smul, smul_mul_assoc]
  | path q =>
    induction g using b.betti_induction x y with
    | add _ _ i j => rw [mul_add, map_add, i, j, map_add, mul_add]
    | smul _ _ i => rw [mul_smul_comm, map_smul, i, map_smul, mul_smul_comm]
    | path p => rw [← betti_trans, lift_betti, s.app_trans, lift_betti, lift_betti]
@[simp] theorem aug_liftLoop (x : C) (f : TWords R α n) :
    aug (b.liftLoop s x f) = aug f := aug_subst ..
@[simp] theorem aug_lift (x y : C) (f : TWords R α n) :
    aug (b.lift s x y f) = aug f := by simp [lift_apply]
theorem orderGE_lift (x y : C) {f : TWords R α n} {m : ℕ}
    (hf : f.OrderGE m) : (b.lift s x y f).OrderGE m := by
  rw [lift_apply, liftLoop]
  exact (hf.subst _ _).mul_left _
theorem lift_W (x y : C) (l : List α) :
    b.lift s x y (W l) =
      s.app (b.refPath x y) * (l.map (fun i => s.app (b.gen x i) - 1)).prod := by
  rw [lift_apply, liftLoop, subst_W]
theorem map_lift [CommRing S] (s' : PathSeries C S β n) (φ : R →+* S)
    (x y : C) (h : ∀ p : πpath x y, Series.map φ (s.app p) = s'.app p)
    (f : TWords R α n) :
    Series.map φ (b.lift s x y f) = b.lift s' x y (Series.map φ f) := by
  induction f using b.betti_induction x y with
  | add _ _ i j => simp only [map_add, i, j]
  | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
  | path _ => rw [lift_betti, h, map_betti, lift_betti]
theorem trunc_lift {m : ℕ} (s' : PathSeries C R β m) (hle : Bound.fin m ≤ .fin n)
    (x y : C) (h : ∀ p : πpath x y, trunc hle (s.app p) = s'.app p)
    (f : TWords R α n) :
    trunc hle (b.lift s x y f) = b.lift s' x y (trunc hle f) := by
  induction f using b.betti_induction x y <;> simp [*]
end
public def push (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis D β)
    (f : C(C,D)) (x y : C) : TWords R α n →ₗ[R] TWords R β n :=
  b.lift ((b'.bettiSeries R n).pull f) x y
section
variable (b' : PathBasis D β) (f : C(C,D))
@[simp] theorem push_betti (p : πpath x y) :
    b.push R n b' f x y (b.betti R n p) = b'.betti R n (p.map f) :=
  b.lift_betti ((b'.bettiSeries R n).pull f) p
@[simp] theorem aug_push (x y : C) (v : TWords R α n) :
    aug (b.push R n b' f x y v) = aug v := b.aug_lift ..
theorem orderGE_push (x y : C) {v : TWords R α n} {m : ℕ} (h : v.OrderGE m) :
    (b.push R n b' f x y v).OrderGE m := b.orderGE_lift _ x y h
theorem push_mul (x y z : C) (v w : TWords R α n) :
    b.push R n b' f x z (v * w) =
      b.push R n b' f y z v * b.push R n b' f x y w :=
  b.lift_mul ..
theorem map_push [CommRing S] (φ : R →+* S) (x y : C) (v : TWords R α n) :
    Series.map φ (b.push R n b' f x y v) = b.push S n b' f x y (Series.map φ v) := by
  apply map_lift
  simp
theorem trunc_push {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v : TWords R α n) :
    trunc h (b.push R n b' f x y v) = b.push R m b' f x y (trunc h v) := by
  apply trunc_lift
  simp
variable [Finite β]
theorem push_surjective (x y : C) (h : Function.Surjective (fun p : πpath x y => p.map f)) :
    Function.Surjective (b.push R n b' f x y) := by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q, rfl⟩ := h p
    exact ⟨_, b.push_betti b' f q⟩
theorem push_push {E γ : Type*} [TopologicalSpace E]
    (b'' : PathBasis E γ) (g : C(D,E)) (x y : C) (v : TWords R α n) :
    b'.push R n b'' g (f x) (f y) (b.push R n b' f x y v) =
      b.push R n b'' (g.comp f) x y v := by
  induction v using b.betti_induction x y <;> simp [*, map_comp]
end
@[simp] theorem push_id (x y : C) (v : TWords R α n) :
    b.push R n b (.id C) x y v = v := by
  induction v using b.betti_induction x y <;> simp [*]
theorem push_bijective [Finite β] (b' : PathBasis D β) (e : C ≃ₜ D) (x y : C) :
    Function.Bijective (b.push R n b' e x y) := by
  have h : Function.LeftInverse (b'.push R n b e.symm (e x) (e y)) (b.push R n b' e x y) := by
    intro v
    simpa [show (e.symm : C(D,C)).comp e = .id C from ContinuousMap.ext e.left_inv] using
      b.push_push b' e b e.symm x y v
  refine ⟨h.injective, fun w => ⟨b'.push R n b e.symm (e x) (e y) w, ?_⟩⟩
  simpa [show (e : C(C,D)).comp e.symm = .id D from ContinuousMap.ext e.right_inv] using
    b'.push_push b e.symm b' e (e x) (e y) w
variable [Finite β]
public def changeBasis (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (x y : C) : TWords R α n ≃ₗ[R] TWords R β n :=
  LinearEquiv.ofLinearMap (b.lift (b'.bettiSeries R n) x y) (b'.lift (b.bettiSeries R n) x y)
    (b'.betti_ext x y (by simp)) (b.betti_ext x y (by simp))
section
variable (b' : PathBasis C β)
variable {γ : Type*} [Finite γ]
@[simp] theorem changeBasis_symm (x y : C) :
    (b.changeBasis R n b' x y).symm = b'.changeBasis R n b x y := rfl
theorem changeBasis_apply (x y : C) (v : TWords R α n) :
    b.changeBasis R n b' x y v = b.lift (b'.bettiSeries R n) x y v := rfl
@[simp] theorem changeBasis_betti (p : πpath x y) :
    b.changeBasis R n b' x y (b.betti R n p) = b'.betti R n p :=
  b.lift_betti (b'.bettiSeries R n) p
@[simp] theorem changeBasis_self (x y : C) :
    b.changeBasis R n b x y = .refl R _ :=
  LinearEquiv.toLinearMap_injective (b.betti_ext x y (by simp))
@[simp] theorem changeBasis_changeBasis (b'' : PathBasis C γ) (x y : C)
    (v : TWords R α n) :
    b'.changeBasis R n b'' x y (b.changeBasis R n b' x y v) =
      b.changeBasis R n b'' x y v := by
  induction v using b.betti_induction x y <;> simp [*]
@[simp] theorem changeBasis_one (x y : C) :
    b.changeBasis R n b' x y 1 = b'.betti R n (b.refPath x y) :=
  b.lift_one (b'.bettiSeries R n) x y
theorem changeBasis_mul (x y z : C) (u v : TWords R α n) :
    b.changeBasis R n b' x z (u * v) =
      b.changeBasis R n b' y z u * b.changeBasis R n b' x y v :=
  b.lift_mul (b'.bettiSeries R n) x y z u v
@[simp] theorem aug_changeBasis (x y : C) (v : TWords R α n) :
    aug (b.changeBasis R n b' x y v) = aug v := b.aug_lift ..
@[simp] theorem orderGE_changeBasis (x y : C) (v : TWords R α n) (m : ℕ) :
    (b.changeBasis R n b' x y v).OrderGE m ↔ v.OrderGE m := by
  refine ⟨fun h => ?_, b.orderGE_lift _ x y⟩
  rw [← (b.changeBasis R n b' x y).symm_apply_apply v, changeBasis_symm]
  exact b'.orderGE_lift _ x y h
theorem map_changeBasis [CommRing S] (φ : R →+* S) (x y : C) (v : TWords R α n) :
    Series.map φ (b.changeBasis R n b' x y v) =
      b.changeBasis S n b' x y (Series.map φ v) := by
  simp only [changeBasis_apply]
  apply map_lift
  simp
theorem trunc_changeBasis {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v : TWords R α n) :
    trunc h (b.changeBasis R n b' x y v) =
      b.changeBasis R m b' x y (trunc h v) := by
  simp only [changeBasis_apply]
  apply trunc_lift
  simp
theorem push_id_eq (x y : C) :
    b.push R n b' (.id C) x y = (b.changeBasis R n b' x y).toLinearMap :=
  b.betti_ext x y (by simp)
end
public def transport (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (a : C) (p : πpath x y) : TWords R α n ≃ₗ[R] TWords R β n :=
  (b.changeBasis R n b' a x).trans (Units.mulLeftLinearEquiv R _ (b'.isUnit_betti p).unit)
variable (b' : PathBasis C β)
theorem transport_apply (a : C) (p : πpath x y) (v : TWords R α n) :
    b.transport R n b' a p v =
      b'.betti R n p * b.changeBasis R n b' a x v := rfl
@[simp] theorem transport_betti (p : πpath x y) (q : πpath a x) :
    b.transport R n b' a p (b.betti R n q) = b'.betti R n (q.trans p) := by
  rw [transport_apply, changeBasis_betti, betti_trans]
@[simp] theorem transport_refl (a x : C) :
    b.transport R n b' a (refl x) = b.changeBasis R n b' a x :=
  LinearEquiv.ext fun _ => by simp [transport_apply]
theorem transport_same (a : C) (p : πpath x y) (v : TWords R α n) :
    b.transport R n b a p v = b.betti R n p * v := by simp [transport_apply]
theorem transport_transport {γ : Type*} [Finite γ] (b'' : PathBasis C γ)
    (a : C) (p : πpath x y) (q : πpath y z) (v : TWords R α n) :
    b'.transport R n b'' a q (b.transport R n b' a p v) =
      b.transport R n b'' a (p.trans q) v := by
  induction v using b.betti_induction a x <;> simp [*, -betti_trans]
@[simp] theorem transport_symm (a : C) (p : πpath x y) :
    (b.transport R n b' a p).symm = b'.transport R n b a p.symm :=
  LinearEquiv.ext fun _ => (b.transport R n b' a p).injective (by simp [transport_transport])
@[simp] theorem aug_transport (a : C) (p : πpath x y) (v : TWords R α n) :
    aug (b.transport R n b' a p v) = aug v := by simp [transport_apply]
@[simp] theorem orderGE_transport (a : C) (p : πpath x y) (v : TWords R α n) (m : ℕ) :
    (b.transport R n b' a p v).OrderGE m ↔ v.OrderGE m := by
  constructor
  · intro h
    rw [← (b.transport R n b' a p).symm_apply_apply v, transport_symm, transport_apply]
    exact OrderGE.mul_left (by simpa) _
  · intro h
    rw [transport_apply]
    exact OrderGE.mul_left (by simpa) _
theorem map_transport [CommRing S] (φ : R →+* S) (a : C) (p : πpath x y) (v : TWords R α n) :
    Series.map φ (b.transport R n b' a p v) =
      b.transport S n b' a p (Series.map φ v) := by
  simp [transport_apply, map_changeBasis]
theorem trunc_transport {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (a : C) (p : πpath x y) (v : TWords R α n) :
    trunc h (b.transport R n b' a p v) =
      b.transport R m b' a p (trunc h v) := by
  simp [transport_apply, trunc_changeBasis]
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Gauge.Basis ===
section
section
noncomputable section
open Function Matrix Module
open scoped TensorProduct Kronecker
variable {i : Type*} [DecidableEq i] [Fintype i]
variable {j : Type*} [DecidableEq j] [Fintype j]
variable {k : Type*} [DecidableEq k] [Fintype k]
variable {l : Type*} [DecidableEq l] [Fintype l]
section Ring
variable {R S : Type*} [CommRing R] [CommRing S]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {Q : Type*} [AddCommGroup Q] [Module R Q]
namespace LinearMap
variable (σ : R →+* S) (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (e : Basis l R Q)
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
public def toMatrixOver : Matrix j i S := (toMatrix b c f).map σ
omit [DecidableEq j] in
lemma toMatrixOver_apply (y : j) (x : i) :
    toMatrixOver σ b c f y x = σ (c.repr (f (b x)) y) := by
  rw [toMatrixOver, Matrix.map_apply, toMatrix_apply]
@[simp] lemma toMatrixOver_id :
    toMatrixOver σ b b LinearMap.id = 1 := by
  rw [toMatrixOver, toMatrix_id]
  exact Matrix.map_one _ (map_zero σ) (map_one σ)
omit [DecidableEq k] in
lemma toMatrixOver_comp :
    toMatrixOver σ b d (g ∘ₗ f) = toMatrixOver σ c d g * toMatrixOver σ b c f := by
  unfold toMatrixOver
  rw [toMatrix_comp b c d, Matrix.map_mul]
omit [DecidableEq j] in
lemma toMatrix_bc [Algebra R S] :
    toMatrix (b.baseChange S) (c.baseChange S) (f.baseChange S) =
      toMatrixOver (algebraMap R S) b c f := by
  ext y x
  rw [toMatrix_apply, Basis.baseChange_apply, baseChange_tmul,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, toMatrixOver_apply]
omit [DecidableEq l] in
lemma toMatrix_square_iff (f₁ : M →ₗ[R] N) (f₂ : N →ₗ[R] Q)
    (g₁ : M →ₗ[R] P) (g₂ : P →ₗ[R] Q) :
    toMatrix c e f₂ * toMatrix b c f₁ = toMatrix d e g₂ * toMatrix b d g₁ ↔
      ∀ x, f₂ (f₁ x) = g₂ (g₁ x) := by
  rw [← toMatrix_comp, ← toMatrix_comp, (toMatrix b e).injective.eq_iff]
  exact DFunLike.ext_iff
omit [DecidableEq j] in
lemma toMatrix_mulVec_equivFun (x : M) :
    toMatrix b c f *ᵥ b.equivFun x = c.equivFun (f x) :=
  toMatrix_mulVec_repr b c f x
omit [DecidableEq j] in
lemma toMatrix_equivFun_comp :
    (toMatrix b c f).mulVecLin ∘ₗ b.equivFun = c.equivFun.toLinearMap ∘ₗ f :=
  DFunLike.ext _ _ (toMatrix_mulVec_equivFun b c f)
omit [DecidableEq k] in
lemma exact_toMatrix_mulVec :
    Exact (toMatrix b c f).mulVec (toMatrix c d g).mulVec ↔ Exact f g :=
  Exact.iff_of_ladder_linearEquiv
    (toMatrix_equivFun_comp b c f) (toMatrix_equivFun_comp c d g)
omit [DecidableEq j] in
private lemma toMatrix_comp_equivFun :
    (toMatrix b c f).mulVec ∘ b.equivFun.toEquiv = c.equivFun.toEquiv ∘ f :=
  funext (toMatrix_mulVec_equivFun b c f)
omit [DecidableEq j] in
lemma injective_toMatrix_mulVec : Injective (toMatrix b c f).mulVec ↔ Injective f := by
  rw [← b.equivFun.toEquiv.injective_comp, toMatrix_comp_equivFun, Equiv.comp_injective]
omit [DecidableEq j] in
lemma surjective_toMatrix_mulVec : Surjective (toMatrix b c f).mulVec ↔ Surjective f := by
  rw [← b.equivFun.toEquiv.surjective_comp, toMatrix_comp_equivFun, Equiv.comp_surjective]
end LinearMap
namespace LinearEquiv
open LinearMap
variable (b : Basis i R M) (c : Basis i R N) (d : Basis i R P)
  (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P)
public def toGL : GL i R where
  val := toMatrix b c e.toLinearMap
  inv := toMatrix c b e.symm.toLinearMap
  val_inv := by rw [← toMatrix_comp]; simp [toMatrix_id]
  inv_val := by rw [← toMatrix_comp]; simp [toMatrix_id]
lemma val_toGL : (toGL b c e).val = toMatrix b c e.toLinearMap := rfl
@[simp] lemma toGL_refl : toGL b b (LinearEquiv.refl R M) = 1 :=
  Units.ext (toMatrix_id b)
@[simp] lemma toGL_symm : toGL c b e.symm = (toGL b c e)⁻¹ :=
  Units.ext rfl
lemma toGL_trans : toGL b d (e.trans e') = toGL c d e' * toGL b c e :=
  Units.ext (toMatrix_comp b c d e'.toLinearMap e.toLinearMap)
public def ofGL (u : GL i R) : M ≃ₗ[R] N :=
  .ofLinearMap (Matrix.toLin b c u.val) (Matrix.toLin c b u.inv)
    (by rw [← Matrix.toLin_mul, u.val_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, u.inv_val, Matrix.toLin_one])
@[simp] lemma toGL_ofGL (u : GL i R) : toGL b c (ofGL b c u) = u :=
  Units.ext (toMatrix_toLin b c u.val)
@[simp] lemma ofGL_toGL : ofGL b c (toGL b c e) = e :=
  LinearEquiv.toLinearMap_injective (Matrix.toLin_toMatrix b c e.toLinearMap)
end LinearEquiv
variable (S) [Algebra R S]
namespace TensorProduct
variable (R M N)
public def baseChangeTensor :
    ((S ⊗[R] M) ⊗[S] (S ⊗[R] N)) ≃ₗ[S] S ⊗[R] (M ⊗[R] N) :=
  AlgebraTensorModule.tensorTensorTensorComm R R S S S M S N ≪≫ₗ
    AlgebraTensorModule.congr (TensorProduct.lid S S) (.refl R _)
variable {S M N}
@[simp] lemma baseChangeTensor_tmul (s t : S) (m : M) (n : N) :
    baseChangeTensor R S M N ((s ⊗ₜ[R] m) ⊗ₜ[S] (t ⊗ₜ[R] n)) =
      (s * t) ⊗ₜ[R] (m ⊗ₜ[R] n) :=
  rfl
end TensorProduct
namespace LinearMap
variable (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (μ : M →ₗ[R] N →ₗ[R] P)
public def baseChange₂ :
    (S ⊗[R] M) →ₗ[S] (S ⊗[R] N) →ₗ[S] (S ⊗[R] P) :=
  TensorProduct.curry
    ((TensorProduct.lift μ).baseChange S ∘ₗ TensorProduct.baseChangeTensor R S M N)
@[simp] lemma baseChange₂_tmul (s t : S) (m : M) (n : N) :
    baseChange₂ S μ (s ⊗ₜ[R] m) (t ⊗ₜ[R] n) = (s * t) ⊗ₜ[R] μ m n :=
  rfl
lemma lift_baseChange₂ :
    TensorProduct.lift (baseChange₂ S μ) =
      (TensorProduct.lift μ).baseChange S ∘ₗ TensorProduct.baseChangeTensor R S M N :=
  TensorProduct.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
omit [DecidableEq k] in
lemma toMatrix_lift_bc :
    toMatrix ((b.baseChange S).tensorProduct (c.baseChange S)) (d.baseChange S)
        (TensorProduct.lift (baseChange₂ S μ)) =
      toMatrixOver (algebraMap R S) (b.tensorProduct c) d (TensorProduct.lift μ) := by
  ext z ⟨x, y⟩
  rw [toMatrix_apply, Basis.tensorProduct_apply, TensorProduct.lift.tmul,
    Basis.baseChange_apply, Basis.baseChange_apply, baseChange₂_tmul, mul_one,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, toMatrixOver_apply,
    Basis.tensorProduct_apply, TensorProduct.lift.tmul]
variable {M' : Type*} [AddCommGroup M'] [Module R M']
variable {N' : Type*} [AddCommGroup N'] [Module R N']
variable {P' : Type*} [AddCommGroup P'] [Module R P']
variable {i' : Type*} [DecidableEq i'] [Fintype i']
variable {j' : Type*} [DecidableEq j'] [Fintype j']
variable {k' : Type*} [DecidableEq k'] [Fintype k']
omit [DecidableEq k'] in
lemma toMatrix_bilinear_square_iff
    (b' : Basis i' R M') (c' : Basis j' R N') (d' : Basis k' R P')
    (μ' : M' →ₗ[R] N' →ₗ[R] P')
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : P →ₗ[R] P') :
    toMatrix d d' h * toMatrix (b.tensorProduct c) d (TensorProduct.lift μ) =
      toMatrix (b'.tensorProduct c') d' (TensorProduct.lift μ') *
        (toMatrix b b' f ⊗ₖ toMatrix c c' g) ↔
    ∀ x y, h (μ x y) = μ' (f x) (g y) := by
  have hm : toMatrix b b' f ⊗ₖ toMatrix c c' g =
      toMatrix (b.tensorProduct c) (b'.tensorProduct c') (TensorProduct.map f g) :=
    (TensorProduct.toMatrix_map ..).symm
  rw [hm, toMatrix_square_iff]
  constructor
  · intro hf x y
    simpa only [TensorProduct.map_tmul, TensorProduct.lift.tmul] using hf (x ⊗ₜ y)
  · intro hf z
    induction z with
    | zero => simp
    | tmul => rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hf]
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
end LinearMap
end Ring
namespace LinearMap
variable {R S : Type*} [Field R] [Field S]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable (σ : R →+* S) (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
omit [DecidableEq k] in
lemma exact_toMatrixOver_mulVec :
    Exact (toMatrixOver σ b c f).mulVec (toMatrixOver σ c d g).mulVec ↔ Exact f g := by
  let := σ.toAlgebra
  change Exact (toMatrixOver (algebraMap R S) b c f).mulVec
    (toMatrixOver (algebraMap R S) c d g).mulVec ↔ _
  rw [← toMatrix_bc, ← toMatrix_bc, exact_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact ..
omit [DecidableEq j] in
lemma injective_toMatrixOver_mulVec :
    Injective (toMatrixOver σ b c f).mulVec ↔ Injective f := by
  let := σ.toAlgebra
  change Injective (toMatrixOver (algebraMap R S) b c f).mulVec ↔ _
  rw [← toMatrix_bc, injective_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective ..
omit [DecidableEq j] in
lemma surjective_toMatrixOver_mulVec :
    Surjective (toMatrixOver σ b c f).mulVec ↔ Surjective f := by
  let := σ.toAlgebra
  change Surjective (toMatrixOver (algebraMap R S) b c f).mulVec ↔ _
  rw [← toMatrix_bc, surjective_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_surjective_iff_surjective ..
omit [DecidableEq j] in
lemma bijective_toMatrixOver_mulVec :
    Bijective (toMatrixOver σ b c f).mulVec ↔ Bijective f :=
  and_congr (injective_toMatrixOver_mulVec ..) (surjective_toMatrixOver_mulVec ..)
end LinearMap
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular ===
section
section
namespace Matrix
variable {m n α β R S : Type*}
public def BlockStrictTriangular [Zero R] [Preorder α] (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0
public def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1 : Matrix m m R) i j
section Depth
variable [Preorder α]
open scoped Classical in
public noncomputable def blockDepth [Fintype m] (b : m → α) (i : m) : ℕ :=
  Finset.card {j | b j < b i}
theorem blockDepth_lt_card [Fintype m] (b : m → α) (i : m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
theorem blockDepth_lt [Fintype m] {b : m → α} {i j : m} (h : b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
end Depth
section Strict
variable {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockStrictTriangular_zero [Preorder α] [Zero R] :
    BlockStrictTriangular (0 : Matrix m m R) b := fun _ _ _ => rfl
namespace BlockStrictTriangular
section
variable [Preorder α] [Zero R]
theorem lt (h : M.BlockStrictTriangular b) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)
theorem blockTriangular (h : M.BlockStrictTriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockStrictTriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockStrictTriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockStrictTriangular b) :
    M.transpose.BlockStrictTriangular (OrderDual.toDual ∘ b) := fun _ _ hij => h hij
protected theorem submatrix (h : M.BlockStrictTriangular b) (f : n → m) :
    (M.submatrix f f).BlockStrictTriangular (b ∘ f) := fun _ _ hij => h hij
protected theorem map [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    (h : M.BlockStrictTriangular b) (f : F) : (M.map f).BlockStrictTriangular b :=
  fun _ _ hij => by rw [map_apply, h hij, map_zero]
protected theorem smul [SMulZeroClass S R] (h : M.BlockStrictTriangular b) (a : S) :
    (a • M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [smul_apply, h hij, smul_zero]
end
protected theorem add [Preorder α] [AddZeroClass R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
protected theorem neg [Preorder α] [NegZeroClass R] (h : M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply, h hij, neg_zero]
protected theorem sub [Preorder α] [SubNegZeroMonoid R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M - N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [sub_apply, h hij, k hij, sub_eq_add_neg, neg_zero, add_zero]
protected theorem sum {ι : Type*} [Preorder α] [AddCommMonoid R] {s : Finset ι}
    {f : ι → Matrix m m R} (h : ∀ i ∈ s, (f i).BlockStrictTriangular b) :
    (∑ i ∈ s, f i).BlockStrictTriangular b := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij
section
variable [Fintype m] [NonUnitalNonAssocSemiring R]
theorem mul_of_le [Preorder α] (h : M.BlockStrictTriangular b)
    (k : ∀ ⦃i j⦄, N i j ≠ 0 → b i ≤ b j) :
    (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))
protected theorem mul [Preorder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le
theorem mul_blockTriangular [LinearOrder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => le_of_not_gt fun hij => hn (k hij)
theorem blockTriangular_mul [LinearOrder α] (h : N.BlockStrictTriangular b)
    (k : M.BlockTriangular b) : (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  have hm : b i ≤ b l := le_of_not_gt fun hi => left_ne_zero_of_mul hne (k hi)
  exact hij (hm.trans_lt (h.lt (right_ne_zero_of_mul hne)))
end
variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]
protected theorem pow (h : M.BlockStrictTriangular b) (k : ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem depth_add_length_le {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hne : l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j := by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl, _⟩ := hne
    simp
  | cons M l ih =>
    rw [List.prod_cons, mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi := blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj := ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega
theorem prod_eq_zero {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hlen : Fintype.card m ≤ l.length) : l.prod = 0 := by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))
theorem pow_card_eq_zero (h : M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b := b) (by simpa using fun _ => h) (by simp)
theorem isNilpotent (h : M.BlockStrictTriangular b) : IsNilpotent M :=
  ⟨_, h.pow_card_eq_zero⟩
end BlockStrictTriangular
end Strict
section Unit
variable [DecidableEq m] [Preorder α] {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1 : Matrix m m R) b := fun _ _ _ => rfl
theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular, BlockStrictTriangular, sub_apply, sub_eq_zero]
namespace BlockUnitriangular
theorem sub_one [AddGroup R] [One R] (h : M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h
section
variable [Zero R] [One R]
protected theorem diag (h : M.BlockUnitriangular b) (i : m) : M i i = 1 := by
  rw [h (lt_irrefl _), one_apply_eq]
theorem eq_zero (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : ¬ b i < b j) : M i j = 0 := by
  rw [h hij, one_apply_ne hne]
theorem lt (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)
theorem le (h : M.BlockUnitriangular b) (hij : M i j ≠ 0) : b i ≤ b j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le
theorem mk (hd : ∀ i, M i i = 1) (hlt : ∀ ⦃i j⦄, i ≠ j → M i j ≠ 0 → b i < b j) :
    M.BlockUnitriangular b := by
  intro i j hij
  rw [one_apply]
  split_ifs with hij'
  · subst j; exact hd _
  · exact of_not_not fun h => hij (hlt hij' h)
theorem blockTriangular (h : M.BlockUnitriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h.eq_zero (fun e => hij.ne' (congrArg b e)) hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockUnitriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockUnitriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockUnitriangular b) :
    M.transpose.BlockUnitriangular (OrderDual.toDual ∘ b) :=
  mk h.diag fun _ _ hne hij => h.lt hne.symm hij
protected theorem submatrix [DecidableEq n] (h : M.BlockUnitriangular b)
    {f : n → m} (hf : Function.Injective f) :
    (M.submatrix f f).BlockUnitriangular (b ∘ f) :=
  mk (fun _ => h.diag _) fun _ _ hne hij => h.lt (hf.ne hne) hij
protected theorem map [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h : M.BlockUnitriangular b) (f : F) : (M.map f).BlockUnitriangular b := by
  intro i j hij
  rw [map_apply, h hij, one_apply, one_apply]
  split <;> simp
protected theorem fromBlocks [DecidableEq n] {c : n → α} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M.fromBlocks 0 0 P).BlockUnitriangular (Sum.elim b c) := by
  rintro (i|i) (j|j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
  · simp [h hij, one_apply]
  · simp
  · simp
  · simp [k hij, one_apply]
end
open scoped Kronecker in
protected theorem kronecker [DecidableEq n] [Preorder β] [MulZeroOneClass R]
    {c : n → β} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M ⊗ₖ P).BlockUnitriangular (Prod.map b c) := by
  refine mk (by simp [kroneckerMap_apply, h.diag, k.diag]) ?_
  rintro ⟨i,j⟩ ⟨l,p⟩ hne hij
  have hM : M i l ≠ 0 := left_ne_zero_of_mul hij
  have hP : P j p ≠ 0 := right_ne_zero_of_mul hij
  refine lt_of_le_not_ge ⟨h.le hM, k.le hP⟩ fun hle => hne (Prod.ext ?_ ?_)
  · exact of_not_not fun hn => (h.lt hn hM).not_ge hle.1
  · exact of_not_not fun hn => (k.lt hn hP).not_ge hle.2
theorem add [AddZeroClass R] [One R] (h : M.BlockUnitriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
variable [Fintype m]
protected theorem mul [NonAssocSemiring R] (h : M.BlockUnitriangular b)
    (k : N.BlockUnitriangular b) : (M * N).BlockUnitriangular b := by
  intro i j hij
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, k hij, one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))
protected theorem pow [Semiring R] (h : M.BlockUnitriangular b) (k : ℕ) :
    (M ^ k).BlockUnitriangular b := by
  induction k with
  | zero => rw [pow_zero]; exact blockUnitriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul h
protected theorem list_prod [Semiring R] {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockUnitriangular b) : l.prod.BlockUnitriangular b := by
  induction l with
  | nil => exact blockUnitriangular_one
  | cons M l ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)
section
variable [Ring R]
theorem isUnit (h : M.BlockUnitriangular b) : IsUnit M := by
  simpa using h.sub_one.isNilpotent.isUnit_one_add
theorem left_inverse_eq (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1), (1 - M) ^ i := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  have he := mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel, pow_succ, hw.pow_card_eq_zero, zero_mul, sub_zero] at he
  exact left_inv_eq_right_inv k he
theorem left_inverse (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N.BlockUnitriangular b := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k, Finset.sum_range_succ', pow_zero, add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)
end
variable [CommRing R]
protected theorem det (h : M.BlockUnitriangular b) : M.det = 1 := by
  have h' := h.mono (@blockDepth_lt _ _ _ _ b)
  rw [h'.blockTriangular.det]
  apply Finset.prod_eq_one
  intro a _
  have he : M.toSquareBlock (blockDepth b) a = 1 := by
    ext i j
    have hb : blockDepth b i = blockDepth b j := i.prop.trans j.prop.symm
    change M i j = _
    simp only [h' (not_lt_of_ge hb.ge), one_apply, Subtype.val_inj]
  rw [he, det_one]
theorem inv_mul (h : M.BlockUnitriangular b) : M⁻¹ * M = 1 := nonsing_inv_mul _ (by simp [h.det])
theorem mul_inv (h : M.BlockUnitriangular b) : M * M⁻¹ = 1 := mul_nonsing_inv _ (by simp [h.det])
protected theorem inv (h : M.BlockUnitriangular b) : M⁻¹.BlockUnitriangular b :=
  h.left_inverse h.inv_mul
protected theorem conj [LinearOrder β] {c : m → β} (h : M.BlockUnitriangular c)
    (k : N.BlockTriangular c) (hu : IsUnit N) :
    (N * M * N⁻¹).BlockUnitriangular c := by
  let := hu.invertible
  have hinv := blockTriangular_inv_of_blockTriangular k
  rw [blockUnitriangular_iff]
  simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_inv_of_invertible] using
    (h.sub_one.blockTriangular_mul k).mul_blockTriangular hinv
end BlockUnitriangular
end Unit
end Matrix
end
end

namespace OAI.MT
public def M2 : Prop := ∀ [OAI.NumberTheory.Transcendence.Drive.Closure], OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales → OAI.NumberTheory.Transcendence.LoopD.WorldLaw → OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw → OAI.NumberTheory.Transcendence.LoopD.DRigid
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1
def H1 : Prop := OAI.MT.M2
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3.H2 :=
  fun h1 h2 hm1 => h2 hm1 h1
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1
