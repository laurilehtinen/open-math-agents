import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Model.UnionRelCone
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V]

namespace KarSplit

variable {K M Q : ChainComplex V ℤ} {eK : K ⟶ K} {eM : M ⟶ M} {eQ : Q ⟶ Q} {i : K ⟶ M}
  {q : M ⟶ Q} (S : LTheory.KarSplit eK eM eQ i q)

section Identities

variable (heK : eK ≫ eK = eK) (heM : eM ≫ eM = eM) (heQ : eQ ≫ eQ = eQ)
  (hi : eK ≫ i ≫ eM = i) (hq : eM ≫ q ≫ eQ = q)

include heK in
lemma t_eK (n : ℤ) : S.t n ≫ eK.f n = S.t n := by
  rw [← S.t_kar n]; simp [idem_f heK]

lemma t_eK_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {eK : Quiver.Hom.{_lu0, max _lu1 _lu0} K K} {eM : Quiver.Hom.{_lu0, max _lu1 _lu0} M M} {eQ : Quiver.Hom.{_lu0, max _lu1 _lu0} Q Q} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.KarSplit.{_lu0, _lu1} eK eM eQ i q), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eK eK) eK → ∀ (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.t.{_lu0, _lu1} S n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} eK n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.t.{_lu0, _lu1} S n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplit.t_eK.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
include heM in
lemma eM_t (n : ℤ) : eM.f n ≫ S.t n = S.t n := by
  rw [← S.t_kar n]; simp [idem_f_assoc heM]

include heM in
lemma s_eM (n : ℤ) : S.s n ≫ eM.f n = S.s n := by
  rw [← S.s_kar n]; simp [idem_f heM]

lemma s_eM_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {eK : Quiver.Hom.{_lu0, max _lu1 _lu0} K K} {eM : Quiver.Hom.{_lu0, max _lu1 _lu0} M M} {eQ : Quiver.Hom.{_lu0, max _lu1 _lu0} Q Q} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.KarSplit.{_lu0, _lu1} eK eM eQ i q), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eM eM) eM → ∀ (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} M n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.s.{_lu0, _lu1} S n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} eM n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.s.{_lu0, _lu1} S n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplit.s_eM.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
include heQ in
lemma eQ_s (n : ℤ) : eQ.f n ≫ S.s n = S.s n := by
  rw [← S.s_kar n]; simp [idem_f_assoc heQ]

lemma eQ_s_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {eK : Quiver.Hom.{_lu0, max _lu1 _lu0} K K} {eM : Quiver.Hom.{_lu0, max _lu1 _lu0} M M} {eQ : Quiver.Hom.{_lu0, max _lu1 _lu0} Q Q} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.KarSplit.{_lu0, _lu1} eK eM eQ i q), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eQ eQ) eQ → ∀ (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} M n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} eQ n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.s.{_lu0, _lu1} S n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.s.{_lu0, _lu1} S n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplit.eQ_s.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
include heK heM heQ in
lemma s_t (n : ℤ) : S.s n ≫ S.t n = 0 := by
  have h : S.s n ≫ S.t n = S.s n ≫ (S.t n ≫ i.f n + q.f n ≫ S.s n) ≫ S.t n := by
    rw [S.total, S.s_eM_assoc heM]
  rw [add_comp, comp_add, assoc, assoc, S.it, S.t_eK heK, ← assoc (S.s n) (q.f n), S.sq,
    S.eQ_s_assoc heQ] at h
  simpa using h

include heK hi in
lemma i_t (n : ℤ) : eK.f n ≫ i.f n = i.f n := kar_left_f heK hi n

lemma i_t_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M : ChainComplex.{_lu0, _lu1, 0} V ℤ} {eK : Quiver.Hom.{_lu0, max _lu1 _lu0} K K} {eM : Quiver.Hom.{_lu0, max _lu1 _lu0} M M} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M}, Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eK eK) eK → Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eK (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} i eM)) i → ∀ (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} M n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} eK n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplit.i_t.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
include heM hi in
lemma i_eM (n : ℤ) : i.f n ≫ eM.f n = i.f n := kar_right_f heM hi n

lemma i_eM_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M : ChainComplex.{_lu0, _lu1, 0} V ℤ} {eK : Quiver.Hom.{_lu0, max _lu1 _lu0} K K} {eM : Quiver.Hom.{_lu0, max _lu1 _lu0} M M} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M}, Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eM eM) eM → Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eK (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} i eM)) i → ∀ (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} M n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} eM n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplit.i_eM.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
include heQ hq in
lemma q_eQ (n : ℤ) : q.f n ≫ eQ.f n = q.f n := kar_right_f heQ hq n

include heM hq in
lemma eM_q (n : ℤ) : eM.f n ≫ q.f n = q.f n := kar_left_f heM hq n

include S heK heM heQ hi hq in
lemma i_q (n : ℤ) : i.f n ≫ q.f n = 0 := by
  have h : i.f n ≫ q.f n = i.f n ≫ (S.t n ≫ i.f n + q.f n ≫ S.s n) ≫ q.f n := by
    rw [S.total, i_eM_assoc heM hi]
  rw [add_comp, comp_add, assoc, assoc, ← assoc (i.f n) (S.t n), S.it, i_t_assoc heK hi,
    S.sq, q_eQ heQ hq] at h
  simpa using h

include heK heM in

lemma d_t (a b : ℤ) : M.d a b ≫ S.t b = S.t a ≫ K.d a b + q.f a ≫ S.s a ≫ M.d a b ≫ S.t b := by
  have h : M.d a b ≫ S.t b = eM.f a ≫ M.d a b ≫ S.t b := by
    rw [Hom.comm_assoc, S.eM_t heM]
  have h₂ : S.t a ≫ i.f a ≫ M.d a b ≫ S.t b = S.t a ≫ K.d a b := by
    rw [Hom.comm_assoc, S.it, ← Hom.comm, S.t_eK_assoc heK]
  conv_lhs => rw [h, ← S.total a, add_comp, assoc, assoc, h₂]

include heK heM in

lemma t_d (a b : ℤ) : S.t a ≫ K.d a b = M.d a b ≫ S.t b - q.f a ≫ S.s a ≫ M.d a b ≫ S.t b :=
  eq_sub_of_add_eq (S.d_t heK heM a b).symm

include heK heM heQ in

lemma s_d_t_d (a b c : ℤ) :
    S.s a ≫ M.d a b ≫ S.t b ≫ K.d b c = -(Q.d a b ≫ S.s b ≫ M.d b c ≫ S.t c) := by
  rw [S.t_d heK heM b c, comp_sub, comp_sub, M.d_comp_d_assoc, ← q.comm_assoc, ← assoc (S.s a) (q.f a), S.sq,
    Hom.comm_assoc, S.eQ_s_assoc heQ]
  simp

include heM heQ in

lemma d_s (a b : ℤ) :
    S.s a ≫ M.d a b = Q.d a b ≫ S.s b + S.s a ≫ M.d a b ≫ S.t b ≫ i.f b := by
  have h : S.s a ≫ M.d a b = S.s a ≫ M.d a b ≫ eM.f b := by
    rw [← Hom.comm, S.s_eM_assoc heM]
  rw [h, ← S.total b, comp_add, comp_add, ← q.comm_assoc, ← assoc (S.s a) (q.f a), S.sq,
    Hom.comm_assoc, S.eQ_s heQ, add_comm]

lemma d_s_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {eK : Quiver.Hom.{_lu0, max _lu1 _lu0} K K} {eM : Quiver.Hom.{_lu0, max _lu1 _lu0} M M} {eQ : Quiver.Hom.{_lu0, max _lu1 _lu0} Q Q} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.KarSplit.{_lu0, _lu1} eK eM eQ i q), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eM eM) eM → Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} eQ eQ) eQ → ∀ (a b : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} M b) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.s.{_lu0, _lu1} S a) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} M a b) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} Q a b) (HSFormal.LTheory.KarSplit.s.{_lu0, _lu1} S b)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.s.{_lu0, _lu1} S a) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} M a b) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.t.{_lu0, _lu1} S b) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} i b))))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplit.d_s.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end Identities

section Cone

variable [HasBinaryBiproducts V] (heK : eK ≫ eK = eK) (heM : eM ≫ eM = eM)
  (heQ : eQ ≫ eQ = eQ) (hi : eK ≫ i ≫ eM = i) (hq : eM ≫ q ≫ eQ = q)

def ρ (a b : ℤ) (h : (ComplexShape.down ℤ).Rel a b) : (LTheory.cone q).X a ⟶ K.X b :=
  fstX q a b h ≫ S.t b + sndX q a ≫ S.s a ≫ M.d a b ≫ S.t b

lemma ρ_eq (a b b' : ℤ) (h : (ComplexShape.down ℤ).Rel a b)
    (h' : (ComplexShape.down ℤ).Rel a b') :
    S.ρ a b' h' = S.ρ a b h ≫ (K.XIsoOfEq (by simp at h h'; omega : b = b')).hom := by
  obtain rfl : b' = b := by simp at h h'; omega
  simp

@[simp]
lemma inlX_ρ (a b : ℤ) (h : (ComplexShape.down ℤ).Rel a b) :
    inlX q b a h ≫ S.ρ a b h = S.t b := by
  simp [ρ]

@[simp] lemma inlX_ρ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {eK : Quiver.Hom.{_lu0, max _lu1 _lu0} K K} {eM : Quiver.Hom.{_lu0, max _lu1 _lu0} M M} {eQ : Quiver.Hom.{_lu0, max _lu1 _lu0} Q Q} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.KarSplit.{_lu0, _lu1} eK eM eQ i q) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (a b : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) a b) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K b) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} q b a h) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.ρ.{_lu0, _lu1} S a b h) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.t.{_lu0, _lu1} S b) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplit.inlX_ρ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inrX_ρ (a b : ℤ) (h : (ComplexShape.down ℤ).Rel a b) :
    inrX q a ≫ S.ρ a b h = S.s a ≫ M.d a b ≫ S.t b := by
  simp [ρ]

@[simp] lemma inrX_ρ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K M Q : ChainComplex.{_lu0, _lu1, 0} V ℤ} {eK : Quiver.Hom.{_lu0, max _lu1 _lu0} K K} {eM : Quiver.Hom.{_lu0, max _lu1 _lu0} M M} {eQ : Quiver.Hom.{_lu0, max _lu1 _lu0} Q Q} {i : Quiver.Hom.{_lu0, max _lu1 _lu0} K M} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} M Q} (S : HSFormal.LTheory.KarSplit.{_lu0, _lu1} eK eM eQ i q) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (a b : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) a b) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} K b) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} q a) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.ρ.{_lu0, _lu1} S a b h) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.s.{_lu0, _lu1} S a) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} M a b) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.KarSplit.t.{_lu0, _lu1} S b) h_1))) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarSplit.inrX_ρ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
include heK heM heQ in

lemma d_ρ (a b c : ℤ) (hab : (ComplexShape.down ℤ).Rel a b)
    (hbc : (ComplexShape.down ℤ).Rel b c) :
    (LTheory.cone q).d a b ≫ S.ρ b c hbc = -(S.ρ a b hab ≫ K.d b c) := by
  apply ext_from_X q b a hab
  · rw [homotopyCofiber_d, inlX_d_assoc q a b c hab hbc]
    simp only [add_comp, assoc, inlX_ρ, inrX_ρ, neg_comp, inlX_ρ_assoc, comp_neg]
    rw [S.t_d heK heM b c]
    abel
  · rw [homotopyCofiber_d, inrX_d_assoc]
    simp only [inrX_ρ, inrX_ρ_assoc, comp_neg]
    rw [S.s_d_t_d heK heM heQ]
    simp

include heM heQ in
lemma coneMap_ρ (hc : eM ≫ q = q ≫ eQ) (a b : ℤ) (h : (ComplexShape.down ℤ).Rel a b) :
    (LTheory.coneMap eM eQ hc).f a ≫ S.ρ a b h = S.ρ a b h := by
  simp [ρ, coneMap_f_fstX_assoc, coneMap_f_sndX_assoc, S.eM_t heM, S.eQ_s_assoc heQ]

include heK in
lemma ρ_eK (a b : ℤ) (h : (ComplexShape.down ℤ).Rel a b) :
    S.ρ a b h ≫ eK.f b = S.ρ a b h := by
  simp [ρ, add_comp, S.t_eK heK]

def hcone (a b : ℤ) (h : (ComplexShape.down ℤ).Rel b a) : (LTheory.cone q).X a ⟶ (LTheory.cone q).X b :=
  sndX q a ≫ S.s a ≫ inlX q a b h

def conePi (hc : eM ≫ q = q ≫ eQ) : LTheory.cone q ⟶ LTheory.cone q :=
  LTheory.coneMap eM eQ hc - Homotopy.nullHomotopicMap' S.hcone

include heM heQ in
lemma conePi_f (hc : eM ≫ q = q ≫ eQ) (m m' : ℤ) (h : (ComplexShape.down ℤ).Rel m m') :
    (S.conePi hc).f m = S.ρ m m' h ≫ i.f m' ≫ inlX q m' m h := by
  obtain rfl : m' = m - 1 := by simp at h; omega
  rw [conePi, sub_f_apply, Homotopy.nullHomotopicMap'_f (down_rel_succ m) (down_rel_pred m)]
  apply ext_from_X q (m - 1) m h
  · simp only [hcone, comp_sub, comp_add, inlX_coneMap_f, homotopyCofiber_d,
      inlX_d_assoc q m (m - 1) (m - 1 - 1) h (down_rel_pred (m - 1)), add_comp, neg_comp, assoc,
      inlX_sndX_assoc, zero_comp, inrX_sndX_assoc, comp_zero, neg_zero, zero_add, add_zero,
      inlX_ρ_assoc]
    rw [← S.total (m - 1), add_comp, assoc, assoc]
    exact add_sub_cancel_right _ _
  · simp only [hcone, comp_sub, comp_add, inrX_coneMap_f, homotopyCofiber_d, inrX_d_assoc,
      inrX_sndX_assoc, assoc, inlX_d q (m + 1) m (m - 1) (down_rel_succ m) h, comp_neg,
      inrX_ρ_assoc]
    rw [S.d_s_assoc heM heQ m (m - 1) (inlX q (m - 1) m h), ← assoc (S.s m) (q.f m), S.sq]
    simp only [add_comp, assoc, neg_add]
    rw [sub_eq_iff_eq_add]
    abel

def conePiHomotopy (hc : eM ≫ q = q ≫ eQ) : Homotopy (LTheory.coneMap eM eQ hc) (S.conePi hc) :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy' S.hcone).add (Homotopy.refl (S.conePi hc)))
    (by rw [conePi]; abel) (zero_add _)

end Cone

section Dual

variable [HasBinaryBiproducts V] {J : Compression.StrictInvolution V} {n : ℤ} (heK : eK ≫ eK = eK)
  (heM : eM ≫ eM = eM) (heQ : eQ ≫ eQ = eQ)

include heK heM heQ in

def coneDualInv : Compression.dualComplex J n K ⟶ Compression.dualComplex J (n + 1) (LTheory.cone q) where
  f r := r.negOnePow • J.star (S.ρ (n + 1 - r) (n - r) (down_rel_sub n r))
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp at h; omega
    have hab : (ComplexShape.down ℤ).Rel (n + 1 - r') (n + 1 - (r' + 1)) := by simp; omega
    simp only [dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
      ← J.star_comp]
    rw [S.d_ρ heK heM heQ _ _ _ hab (down_rel_sub n (r' + 1)),
      S.ρ_eq _ _ _ hab (down_rel_sub n r'), assoc, XIsoOfEq_hom_comp_d, J.star_neg, smul_neg,
      Int.units_mul_self, Int.negOnePow_succ, mul_neg, Int.units_mul_self, Units.neg_smul]

@[simp]
lemma coneDualInv_f (r : ℤ) : (S.coneDualInv heK heM heQ (J := J) (n := n)).f r =
    r.negOnePow • J.star (S.ρ (n + 1 - r) (n - r) (down_rel_sub n r)) := rfl

variable (hi : eK ≫ i ≫ eM = i) (hq : eM ≫ q ≫ eQ = q)

lemma coneDualInv_comp_coneDualFst (hiq : i ≫ q = 0) :
    S.coneDualInv heK heM heQ ≫ LTheory.coneDualFst (J := J) (N := n) q i hiq = Compression.dualHom J n eK := by
  ext r
  simp only [comp_f, coneDualInv_f, coneDualFst_f, Linear.units_smul_comp, Linear.comp_units_smul,
    smul_smul, Int.units_mul_self, one_smul, ← J.star_comp, assoc, inlX_ρ, S.it, dualHom_f]

lemma coneDualFst_comp_coneDualInv (hc : eM ≫ q = q ≫ eQ) (hiq : i ≫ q = 0) :
    LTheory.coneDualFst (J := J) (N := n) q i hiq ≫ S.coneDualInv heK heM heQ =
      Compression.dualHom J (n + 1) (S.conePi hc) := by
  ext r
  simp only [comp_f, coneDualInv_f, coneDualFst_f, Linear.units_smul_comp, Linear.comp_units_smul,
    smul_smul, Int.units_mul_self, one_smul, ← J.star_comp, assoc, dualHom_f,
    S.conePi_f heM heQ hc (n + 1 - r) (n - r) (down_rel_sub n r)]

include S heK heM heQ in

theorem isKarEquiv_coneDualFst (hc : eM ≫ q = q ≫ eQ) (hiq : i ≫ q = 0) :
    LTheory.IsKarEquiv (Compression.dualHom J (n + 1) (LTheory.coneMap eM eQ hc)) (Compression.dualHom J n eK)
      (LTheory.coneDualFst (J := J) (N := n) q i hiq) := by
  refine ⟨S.coneDualInv heK heM heQ, ?_,
    ⟨Homotopy.ofEq (S.coneDualInv_comp_coneDualFst heK heM heQ hiq)⟩, ⟨?_⟩⟩
  · ext r
    simp only [comp_f, coneDualInv_f, dualHom_f, Linear.units_smul_comp, Linear.comp_units_smul,
      ← J.star_comp, assoc, S.ρ_eK heK, S.coneMap_ρ heM heQ hc]
  · rw [S.coneDualFst_comp_coneDualInv heK heM heQ hc hiq]
    exact (Compression.dualHomotopy J (n + 1) (S.conePiHomotopy hc)).symm

variable (φ : Compression.dualComplex J n M ⟶ M) (hφ0 : Compression.dualHom J n q ≫ φ ≫ q = 0)

include hφ0 in
lemma star_q_φ_q (r : ℤ) : J.star (q.f (n - r)) ≫ φ.f r ≫ q.f r = 0 := by
  have := congrArg (fun f ↦ f.f r) hφ0
  simpa only [comp_f, dualHom_f, zero_f] using this

include heK heM hφ0 in

def lam : Compression.dualComplex J n K ⟶ Q where
  f r := J.star (S.t (n - r)) ≫ φ.f r ≫ q.f r
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp at h; omega
    have e : J.star (S.t (n - (r' + 1))) ≫ J.star (M.d (n - r') (n - (r' + 1))) =
        J.star (K.d (n - r') (n - (r' + 1))) ≫ J.star (S.t (n - r')) +
          (J.star (S.t (n - (r' + 1))) ≫ J.star (M.d (n - r') (n - (r' + 1))) ≫
            J.star (S.s (n - r'))) ≫ J.star (q.f (n - r')) := by
      conv_lhs => rw [← J.star_comp, S.d_t heK heM, J.star_add]
      simp only [J.star_comp, assoc]
    simp only [assoc]
    rw [Hom.comm, Hom.comm_assoc φ]
    simp only [dualComplex_d]
    rw [Linear.units_smul_comp, Linear.units_smul_comp, Linear.comp_units_smul, reassoc_of% e]
    simp only [add_comp, assoc, star_q_φ_q (q := q) φ hφ0, comp_zero, add_zero]

@[simp]
lemma lam_f (r : ℤ) :
    (S.lam heK heM φ hφ0).f r = J.star (S.t (n - r)) ≫ φ.f r ≫ q.f r := rfl

include heQ hq in
lemma lam_kar : Compression.dualHom J n eK ≫ S.lam heK heM φ hφ0 ≫ eQ = S.lam heK heM φ hφ0 := by
  ext r
  simp only [comp_f, dualHom_f, lam_f, assoc, q_eQ heQ hq]
  rw [← assoc, ← J.star_comp, S.t_eK heK]

include heQ in

lemma relDuality_eq (hφ : Compression.dualHom J n eM ≫ φ = φ) (hiq : i ≫ q = 0)
    (H : Homotopy (Compression.dualHom J n q ≫ φ ≫ q) 0) (hH : ∀ a b, H.hom a b = 0) :
    LTheory.relDuality H = -(LTheory.coneDualFst (J := J) (N := n) q i hiq ≫ S.lam heK heM φ hφ0) := by
  have hφr (r : ℤ) {Z : V} (x : M.X r ⟶ Z) : J.star (eM.f (n - r)) ≫ φ.f r ≫ x = φ.f r ≫ x := by
    rw [← dualHom_f, ← comp_f_assoc, hφ]
  have e (r : ℤ) : J.star (i.f (n - r)) ≫ J.star (S.t (n - r)) ≫ φ.f r ≫ q.f r =
      φ.f r ≫ q.f r := by
    rw [← assoc, ← J.star_comp, eq_sub_of_add_eq (S.total (n - r)), J.star_sub, sub_comp,
      J.star_comp, assoc, star_q_φ_q (q := q) φ hφ0, comp_zero, sub_zero, hφr]
  ext r
  simp only [relDuality_f, LTheory.relTop, hH, comp_zero, add_comp, zero_add, neg_f_apply, comp_f,
    coneDualFst_f, lam_f, Linear.units_smul_comp, assoc, e, Int.negOnePow_succ, Units.neg_smul]

include S heK heM heQ hi hq in
lemma i_comp_q_cone : i ≫ q = 0 := by
  ext n
  exact S.i_q heK heM heQ hi hq n

include heQ hi hq in

theorem isKarEquiv_relDuality (hc : eM ≫ q = q ≫ eQ) (hφ : Compression.dualHom J n eM ≫ φ = φ)
    (H : Homotopy (Compression.dualHom J n q ≫ φ ≫ q) 0) (hH : ∀ a b, H.hom a b = 0)
    (hlam : LTheory.IsKarEquiv (Compression.dualHom J n eK) eQ (S.lam heK heM φ hφ0)) :
    LTheory.IsKarEquiv (Compression.dualHom J (n + 1) (LTheory.coneMap eM eQ hc)) eQ (LTheory.relDuality H) := by
  have hiq := i_comp_q_cone S heK heM heQ hi hq
  rw [S.relDuality_eq heK heM heQ φ hφ0 hφ hiq H hH]
  exact ((S.isKarEquiv_coneDualFst heK heM heQ hc hiq).comp hlam
    (dualHom_idem (coneMap_idem hc heM heQ)) (dualHom_idem heK) heQ).neg

end Dual

end KarSplit

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRelDouble
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V]

namespace Union

abbrev σ (B : LTheory.SymPoincare J N) : LTheory.BdSplit B LTheory.zeroP B := LTheory.BdSplit.ofRight B LTheory.zeroP rfl

variable {B : LTheory.SymPoincare J N} (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg)

lemma β_eq : Glue.β (σ B) X = B.p ≫ X.j := rfl

lemma β_f (r : ℤ) : (Glue.β (σ B) X).f r = X.j.f r := by
  rw [β_eq, comp_f, LTheory.PairOn.p_j_f]

@[simp]
lemma K'_hom_eq (a b : ℤ) (h : (ComplexShape.down ℤ).Rel b a) :
    (Glue.K' (σ B) X Y).hom a b = inlX (Glue.u (σ B) X Y) a b h := by
  rw [Glue.K'_hom, inrCompHomotopy_hom _ _ _ _ h]

lemma K'_hom_eq_zero (a b : ℤ) (h : ¬ (ComplexShape.down ℤ).Rel b a) :
    (Glue.K' (σ B) X Y).hom a b = 0 := by
  rw [Glue.K'_hom, inrCompHomotopy_hom_eq_zero _ _ _ _ h]

lemma HW_hom (a b : ℤ) : (Glue.HW (σ B) X Y).hom a b =
    (Compression.dualHom J N (Glue.ιW (σ B) X Y)).f a ≫ X.δφ.hom a b ≫ (Glue.ιW (σ B) X Y).f b := by
  simp [Glue.HW]

lemma HY_hom (a b : ℤ) : (Glue.HY (σ B) X Y).hom a b =
    (Compression.dualHom J N (Glue.ιY (σ B) X Y)).f a ≫ Y.δφ.hom a b ≫ (Glue.ιY (σ B) X Y).f b := by
  simp [Glue.HY]

lemma G_hom (a b : ℤ) : (Glue.G (σ B) X Y).hom a b =
    (Compression.dualHomotopy J N (Glue.K' (σ B) X Y)).hom a b ≫ (-B.φ).f b ≫ (Glue.β' (σ B) X Y).f b +
      (Compression.dualHom J N (-Glue.c' (σ B) X Y)).f a ≫ (-B.φ).f a ≫ (Glue.K' (σ B) X Y).hom a b := by
  rw [Glue.G, conjHomotopy_refl_hom]

lemma TG_hom (a b : ℤ) : (LTheory.transposeHomotopy J N (Glue.G (σ B) X Y)).hom a b =
    (Compression.dualHom J N (Glue.β' (σ B) X Y)).f a ≫ (-B.φ).f a ≫ (Glue.K' (σ B) X Y).hom a b +
      (Compression.dualHomotopy J N (Glue.K' (σ B) X Y)).hom a b ≫ (-B.φ).f b ≫
        (-Glue.c' (σ B) X Y).f b := by
  rw [Glue.G, transposeHomotopy_conjHomotopy_hom _ _ B.symm.neg]

variable [Linear ℚ V]

lemma union_C : (X.union Y).C = Glue.U (σ B) X Y := rfl

lemma union_p : (X.union Y).p = Glue.pU (σ B) X Y := rfl

lemma union_φ_f (r : ℤ) : (X.union Y).φ.f r = LTheory.relTop (Glue.δφZ (σ B) X Y) r := rfl

lemma δφZ_hom (a b : ℤ) : (Glue.δφZ (σ B) X Y).hom a b = (1 / 2 : ℚ) •
    ((Glue.Hns (σ B) X Y).hom a b + (LTheory.transposeHomotopy J N (Glue.Hns (σ B) X Y)).hom a b) := by
  rw [Glue.δφZ, symmHomotopy_hom, ← transposeHomotopy_hom]
  rfl

lemma sandwich_δφZ {Z₀ Z₁ : V} (a b : ℤ) (P : Z₀ ⟶ (Compression.dualComplex J N (Glue.U (σ B) X Y)).X a)
    (Q : (Glue.U (σ B) X Y).X b ⟶ Z₁) (T : Z₀ ⟶ Z₁)
    (h₁ : P ≫ (Glue.Hns (σ B) X Y).hom a b ≫ Q = T)
    (h₂ : P ≫ (LTheory.transposeHomotopy J N (Glue.Hns (σ B) X Y)).hom a b ≫ Q = T) :
    P ≫ (Glue.δφZ (σ B) X Y).hom a b ≫ Q = T := by
  rw [δφZ_hom, Linear.smul_comp, Linear.comp_smul, add_comp, comp_add, h₁, h₂, ← two_smul ℚ T,
    smul_smul]
  norm_num

end Union

namespace Double

variable {R : LTheory.SymPoincare J N} (X : LTheory.PairOn R)

abbrev Xn : LTheory.PairOn R.neg := X.toPair.neg.toPairOn

@[simp] lemma Xn_pD : (Xn X).pD = X.pD := rfl
@[simp] lemma Xn_j : (Xn X).j = X.j := rfl
lemma Xn_δφ_hom (a b : ℤ) : (Xn X).δφ.hom a b = -X.δφ.hom a b := by
  simp [Xn, LTheory.PairOn.toPair, LTheory.SymPair.toPairOn]

abbrev bS := Glue.bS X (Xn X)

abbrev u := Glue.u (Union.σ R) X (Xn X)

def fold : Glue.S X (Xn X) ⟶ X.D := LTheory.sumFst (bS X) ≫ X.pD - LTheory.sumSnd (bS X) ≫ X.pD

@[simp]
lemma inl_fold : LTheory.sumInl (bS X) ≫ fold X = X.pD := by simp [fold]

@[simp]
lemma inr_fold : LTheory.sumInr (bS X) ≫ fold X = -X.pD := by simp [fold]

@[simp]
lemma inl_fold_f (r : ℤ) : (LTheory.sumInl (bS X)).f r ≫ (fold X).f r = X.pD.f r := by
  rw [← comp_f, inl_fold]

@[simp]
lemma inr_fold_f (r : ℤ) : (LTheory.sumInr (bS X)).f r ≫ (fold X).f r = -X.pD.f r := by
  rw [← comp_f, inr_fold, neg_f_apply]

lemma u_fold : u X ≫ fold X = 0 := by
  simp only [u, Glue.u, add_comp, assoc, inl_fold, inr_fold, comp_neg, Union.β_eq,
    LTheory.PairOn.j_comp_pD, Glue.jY, LTheory.PairOn.p_comp_j, Xn_j]
  simp

def jD : Glue.U (Union.σ R) X (Xn X) ⟶ X.D := desc (u X) (fold X) (Homotopy.ofEq (u_fold X))

@[simp]
lemma inlX_jD (i j : ℤ) (h : (ComplexShape.down ℤ).Rel j i) :
    inlX (u X) i j h ≫ (jD X).f j = 0 := by
  rw [jD, inlX_desc_f _ _ _ _ _ h]
  rfl

@[simp] lemma inlX_jD_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) (i j : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) j i) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) j) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.u.{_lu0, _lu1} X) i j h) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.jD.{_lu0, _lu1} X) j) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.inlX_jD.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inrX_jD (i : ℤ) : inrX (u X) i ≫ (jD X).f i = (fold X).f i := by
  rw [jD, inrX_desc_f]

@[simp] lemma inrX_jD_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) (i : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.u.{_lu0, _lu1} X) i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.jD.{_lu0, _lu1} X) i) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.fold.{_lu0, _lu1} X) i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.inrX_jD.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιW_jD : Glue.ιW (Union.σ R) X (Xn X) ≫ jD X = X.pD := by
  rw [Glue.ιW, assoc, jD, inr_desc, inl_fold]

@[simp]
lemma ιY_jD : Glue.ιY (Union.σ R) X (Xn X) ≫ jD X = -X.pD := by
  rw [Glue.ιY, assoc, jD, inr_desc, inr_fold]

@[simp]
lemma ιW_f_jD_f (r : ℤ) : (Glue.ιW (Union.σ R) X (Xn X)).f r ≫ (jD X).f r = X.pD.f r := by
  rw [← comp_f, ιW_jD]

@[simp]
lemma ιY_f_jD_f (r : ℤ) : (Glue.ιY (Union.σ R) X (Xn X)).f r ≫ (jD X).f r = -X.pD.f r := by
  rw [← comp_f, ιY_jD, neg_f_apply]

@[simp]
lemma K'_hom_jD (a b : ℤ) : (Glue.K' (Union.σ R) X (Xn X)).hom a b ≫ (jD X).f b = 0 := by
  by_cases h : (ComplexShape.down ℤ).Rel b a
  · rw [Union.K'_hom_eq _ _ _ _ h, inlX_jD]
  · rw [Union.K'_hom_eq_zero _ _ _ _ h, zero_comp]

lemma jD_kar : Glue.pU (Union.σ R) X (Xn X) ≫ jD X ≫ X.pD = jD X := by
  ext r
  apply ext_from_X (u X) (r - 1) r (down_rel_pred r)
  · simp
  · simp only [comp_f, inrX_coneMap_f_assoc, inrX_jD_assoc, inrX_jD]
    apply biprod.hom_ext' <;> simp [Glue.pS, fold, comp_f]

def inr' : X.D ⟶ Glue.S X (Xn X) := LTheory.sumInr (bS X)

def diag : X.D ⟶ Glue.S X (Xn X) := LTheory.sumInl (bS X) + inr' X

@[simp]
lemma diag_fst : diag X ≫ LTheory.sumFst (bS X) = 𝟙 _ := by simp [diag, inr']

@[simp]
lemma diag_snd : diag X ≫ LTheory.sumSnd (bS X) = 𝟙 _ := by simp [diag, inr']

@[simp] lemma diag_snd_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.Double.diag.{_lu0, _lu1} X) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.Double.bS.{_lu0, _lu1} X)) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.diag_snd.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma kD_comm : R.p ≫ u X = X.j ≫ X.pD ≫ diag X := by
  simp [u, Glue.u, Union.β_eq, Glue.jY, comp_add, diag, inr']

def kD : LTheory.cone X.j ⟶ Glue.U (Union.σ R) X (Xn X) :=
  LTheory.coneMap R.p (X.pD ≫ diag X) (kD_comm X)

lemma tD_comm : R.p ≫ X.j = u X ≫ LTheory.sumSnd (bS X) ≫ X.pD := by
  simp [u, Glue.u, Glue.jY, add_comp]

def tD : Glue.U (Union.σ R) X (Xn X) ⟶ LTheory.cone X.j :=
  LTheory.coneMap R.p (LTheory.sumSnd (bS X) ≫ X.pD) (tD_comm X)

def sD : X.D ⟶ Glue.U (Union.σ R) X (Xn X) := X.pD ≫ Glue.ιW (Union.σ R) X (Xn X)

def split : LTheory.KarSplit X.coneIdem (Glue.pU (Union.σ R) X (Xn X)) X.pD (kD X) (jD X) :=
  LTheory.KarSplit.ofHom (tD X) (sD X)
    (by
      simp only [tD, coneMap_comp]
      exact coneMap_ext' _ _ (by simp) (by ext r : 1; simp [Glue.pS]))
    (by simp [sD, Glue.ιW_pU])
    (by
      simp only [kD, tD, coneMap_comp]
      exact coneMap_ext' _ _ (by simp) (by simp))
    (by simp [sD])
    (by
      ext r
      apply ext_from_X (u X) (r - 1) r (down_rel_pred r)
      · simp [kD, tD, sD]
      · simp only [kD, tD, sD, comp_f, add_f_apply, comp_add, inrX_coneMap_f_assoc,
          inrX_jD_assoc, inrX_coneMap_f]
        apply biprod.hom_ext' <;> simp [Glue.pS, fold, Glue.ιW, diag, inr', comp_add, add_comp,
          sub_comp])

@[simp]
lemma star_jD_star_ιW (m : ℤ) : J.star ((jD X).f m) ≫ J.star ((Glue.ιW (Union.σ R) X (Xn X)).f m) =
    J.star (X.pD.f m) := by
  rw [← J.star_comp, ιW_f_jD_f]

@[simp] lemma star_jD_star_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) (m : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.jD.{_lu0, _lu1} X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} R) X (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} X) m)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.star_jD_star_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_jD_star_ιY (m : ℤ) : J.star ((jD X).f m) ≫ J.star ((Glue.ιY (Union.σ R) X (Xn X)).f m) =
    -J.star (X.pD.f m) := by
  rw [← J.star_comp, ιY_f_jD_f, J.star_neg]

@[simp] lemma star_jD_star_ιY_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) (m : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.jD.{_lu0, _lu1} X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} R) X (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Neg.neg.{_lu0} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} X) m))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.star_jD_star_ιY.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_jD_star_K' (a b : ℤ) :
    J.star ((jD X).f a) ≫ J.star ((Glue.K' (Union.σ R) X (Xn X)).hom b a) = 0 := by
  rw [← J.star_comp, K'_hom_jD, J.star_zero]

@[simp] lemma star_jD_star_K'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) (a b : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} R) b) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.jD.{_lu0, _lu1} X) a)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} R) X (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) b a)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.star_jD_star_K'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_pD_δφ_pD (a b : ℤ) : J.star (X.pD.f (N - a)) ≫ X.δφ.hom a b ≫ X.pD.f b = X.δφ.hom a b := by
  rw [← dualHom_f, X.δφ_kar]

@[simp]
lemma star_pD_δφ (a b : ℤ) : J.star (X.pD.f (N - a)) ≫ X.δφ.hom a b = X.δφ.hom a b := by
  rw [← X.δφ_kar, ← assoc, ← assoc, ← dualHom_f, ← comp_f, ← dualHom_comp, X.pD_idem,
    assoc, X.δφ_kar]

@[simp]
lemma δφ_pD (a b : ℤ) : X.δφ.hom a b ≫ X.pD.f b = X.δφ.hom a b := by
  rw [← X.δφ_kar, assoc, assoc, ← comp_f, X.pD_idem, X.δφ_kar]

lemma sandHns (a b : ℤ) :
    (Compression.dualHom J N (jD X)).f a ≫ (Glue.Hns (Union.σ R) X (Xn X)).hom a b ≫ (jD X).f b = 0 := by
  rw [Glue.Hns_hom]
  simp only [Union.HW_hom, Union.HY_hom, Union.G_hom, dualHom_f, comp_add, add_comp, assoc,
    star_jD_star_ιW_assoc, star_jD_star_ιY_assoc, ιW_f_jD_f, ιY_f_jD_f, K'_hom_jD, comp_zero,
    dualHomotopy_hom, Linear.comp_units_smul, Linear.units_smul_comp, star_jD_star_K'_assoc,
    zero_comp, smul_zero, zero_add, add_zero, Xn_δφ_hom, homotopyCongr_hom, Homotopy.smul_hom, neg_one_zsmul, neg_comp, comp_neg, neg_neg,
    star_pD_δφ_pD]
  abel

lemma sandTHns (a b : ℤ) :
    (Compression.dualHom J N (jD X)).f a ≫ (LTheory.transposeHomotopy J N (Glue.Hns (Union.σ R) X (Xn X))).hom a b ≫
      (jD X).f b = 0 := by
  have h := congrFun (congrFun (transposeHomFamily_conjMap (J := J) (N := N) (jD X)
    (Glue.Hns (Union.σ R) X (Xn X)).hom) a) b
  rw [transposeHomotopy_hom, ← h]
  have h0 : (fun i k ↦ (Compression.dualHom J N (jD X)).f i ≫ (Glue.Hns (Union.σ R) X (Xn X)).hom i k ≫
      (jD X).f k) = fun _ _ ↦ 0 := funext₂ (sandHns X)
  rw [h0]
  simp [LTheory.transposeHomFamily]

lemma ιW_tD : Glue.ιW (Union.σ R) X (Xn X) ≫ tD X = 0 := by
  rw [Glue.ιW, assoc, tD, Glue.inr_coneMap, ← assoc, sumInl_sumSnd_assoc, zero_comp, zero_comp]

lemma ιY_tD : Glue.ιY (Union.σ R) X (Xn X) ≫ tD X = X.pD ≫ inr X.j := by
  rw [Glue.ιY, assoc, tD, Glue.inr_coneMap, ← assoc, sumInr_sumSnd_assoc]

@[simp]
lemma star_tD_star_ιW (m : ℤ) :
    J.star ((tD X).f m) ≫ J.star ((Glue.ιW (Union.σ R) X (Xn X)).f m) = 0 := by
  rw [← J.star_comp, ← comp_f, ιW_tD, zero_f, J.star_zero]

@[simp] lemma star_tD_star_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) (m : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.tD.{_lu0, _lu1} X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} R) X (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.star_tD_star_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_tD_star_ιY (m : ℤ) :
    J.star ((tD X).f m) ≫ J.star ((Glue.ιY (Union.σ R) X (Xn X)).f m) =
      J.star (inrX X.j m) ≫ J.star (X.pD.f m) := by
  rw [← J.star_comp, ← comp_f, ιY_tD, comp_f, J.star_comp, inr_f]

@[simp] lemma star_tD_star_ιY_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) (m : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.tD.{_lu0, _lu1} X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} R) X (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} X) m)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.star_tD_star_ιY.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_tD_star_K' (a b : ℤ) (h : (ComplexShape.down ℤ).Rel a b) :
    J.star ((tD X).f a) ≫ J.star ((Glue.K' (Union.σ R) X (Xn X)).hom b a) =
      J.star (inlX X.j b a h) ≫ J.star (R.p.f b) := by
  rw [← J.star_comp, Union.K'_hom_eq _ _ _ _ h, tD, inlX_coneMap_f, J.star_comp]

lemma star_tD_star_K'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} R) (a b : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) a b) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} R) b) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Double.tD.{_lu0, _lu1} X) a)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} R) X (HSFormal.LTheory.Double.Xn.{_lu0, _lu1} X)) b a)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} X) b a h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} R) b)) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.star_tD_star_K'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma β'_f_jD_f (m : ℤ) :
    (Glue.β' (Union.σ R) X (Xn X)).f m ≫ (jD X).f m = X.j.f m := by
  rw [Glue.β', comp_f, assoc, ιW_f_jD_f, Union.β_f, LTheory.PairOn.j_pD_f]

@[simp]
lemma c'_f_jD_f (m : ℤ) :
    (Glue.c' (Union.σ R) X (Xn X)).f m ≫ (jD X).f m = -X.j.f m := by
  rw [Glue.c', comp_f, assoc, ιY_f_jD_f, Glue.jY_f, Xn_j, comp_neg, LTheory.PairOn.j_pD_f]

lemma star_p_φ (m : ℤ) : J.star (R.p.f (N - m)) ≫ R.φ.f m = R.φ.f m := by
  rw [← dualHom_f, ← comp_f, R.dualHom_p_comp_φ]

lemma star_p_φ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {R : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (m : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} R) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} R) (HSub.hSub.{0, 0, 0} N m))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} R) m) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} R) m) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Double.star_p_φ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sandT_Hns (b : ℤ) (h : (ComplexShape.down ℤ).Rel (N - (b - 1)) (N - b)) :
    J.star ((tD X).f (N - (b - 1))) ≫ (Glue.Hns (Union.σ R) X (Xn X)).hom (b - 1) b ≫
      (jD X).f b = J.star (inrX X.j (N - (b - 1))) ≫ X.δφ.hom (b - 1) b +
        (b + 1).negOnePow • (J.star (inlX X.j (N - b) (N - (b - 1)) h) ≫ R.φ.f b ≫ X.j.f b) := by
  rw [Glue.Hns_hom]
  simp only [Union.HW_hom, Union.HY_hom, Union.G_hom, dualHom_f, comp_add, add_comp, assoc,
    star_tD_star_ιW_assoc, star_tD_star_ιY_assoc, ιY_f_jD_f, K'_hom_jD, comp_zero,
    dualHomotopy_hom, Linear.comp_units_smul, Linear.units_smul_comp,
    star_tD_star_K'_assoc X _ _ h, zero_comp, zero_add, add_zero, Xn_δφ_hom, homotopyCongr_hom, Homotopy.smul_hom, neg_one_zsmul, neg_comp,
    comp_neg, neg_neg, star_pD_δφ_pD, neg_f_apply, β'_f_jD_f, star_p_φ_assoc, sub_add_cancel,
    Int.negOnePow_succ, Units.neg_smul, smul_neg]
  abel

lemma sandT_THns (b : ℤ) (h : (ComplexShape.down ℤ).Rel (N - (b - 1)) (N - b)) :
    J.star ((tD X).f (N - (b - 1))) ≫
      (LTheory.transposeHomotopy J N (Glue.Hns (Union.σ R) X (Xn X))).hom (b - 1) b ≫
      (jD X).f b = J.star (inrX X.j (N - (b - 1))) ≫ X.δφ.hom (b - 1) b +
        (b + 1).negOnePow • (J.star (inlX X.j (N - b) (N - (b - 1)) h) ≫ R.φ.f b ≫ X.j.f b) := by
  rw [Glue.transposeHomotopy_Hns_hom]
  simp only [Union.HW_hom, Union.HY_hom, Union.TG_hom, dualHom_f, comp_add, add_comp, assoc,
    star_tD_star_ιW_assoc, star_tD_star_ιY_assoc, ιY_f_jD_f, K'_hom_jD, comp_zero,
    dualHomotopy_hom, Linear.comp_units_smul, Linear.units_smul_comp,
    star_tD_star_K'_assoc X _ _ h, zero_comp, zero_add, add_zero, Xn_δφ_hom, homotopyCongr_hom, Homotopy.smul_hom, neg_one_zsmul, neg_comp,
    comp_neg, neg_neg, star_pD_δφ_pD, neg_f_apply, c'_f_jD_f, star_p_φ_assoc, sub_add_cancel,
    Int.negOnePow_succ, Units.neg_smul, smul_neg]
  abel

variable [Linear ℚ V]

lemma jD_union_jD : Compression.dualHom J (N + 1) (jD X) ≫ (X.union (Xn X)).φ ≫ jD X = 0 := by
  ext r
  simp only [comp_f, dualHom_f, LTheory.relTop, assoc, zero_f]; erw [comp_f, Union.union_φ_f]; simp only [LTheory.relTop]; erw [assoc]
  erw [star_f_XIsoOfEq_assoc, ← dualHom_f,
    Union.sandwich_δφZ X (Xn X) _ _ _ _ 0 (sandHns X _ _) (sandTHns X _ _), comp_zero]

lemma hc : Glue.pU (Union.σ R) X (Xn X) ≫ jD X = jD X ≫ X.pD :=
  comm_of_kar (Glue.pU_idem _ X (Xn X)) X.pD_idem (jD_kar X)

lemma hi : X.coneIdem ≫ kD X ≫ Glue.pU (Union.σ R) X (Xn X) = kD X := by
  simp only [kD, coneMap_comp]
  exact coneMap_ext' _ _ (by simp) (by simp [diag, inr', Glue.pS, comp_add, add_comp])

lemma lam_eq : (split X).lam (J := J) (n := N + 1) (Glue.coneIdem_idem X)
    (Glue.pU_idem _ X (Xn X)) (X.union (Xn X)).φ (jD_union_jD X) = LTheory.relDuality X.δφ := by
  ext r
  have h : (ComplexShape.down ℤ).Rel (N - (r - 1)) (N - r) := by simp; omega
  have e : (split X).t (N + 1 - r) = (tD X).f (N + 1 - r) := rfl
  erw [LTheory.KarSplit.lam_f, e, Union.union_φ_f]; simp only [LTheory.relTop, assoc, relDuality_f]
  rw [star_f_XIsoOfEq_assoc,
    Union.sandwich_δφZ X (Xn X) _ _ _ _ _ (sandT_Hns X r h) (sandT_THns X r h), comp_add,
    Glue.XIsoOfEq_star_inrX_assoc, Linear.comp_units_smul,
    Glue.XIsoOfEq_star_inlX_assoc (hk := down_rel_sub N r)]

def doublePair : LTheory.SymPair J (N + 1) where
  bd := X.union (Xn X)
  D := X.D
  pD := X.pD
  pD_idem := X.pD_idem
  support := X.support.mono le_rfl (by omega)
  j := jD X
  j_kar := jD_kar X
  δφ := Homotopy.ofEq (jD_union_jD X)
  δφ_kar r r' := by simp [Homotopy.ofEq]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    funext a b
    simp [Homotopy.ofEq, LTheory.transposeHomFamily]
  poincare := by
    refine (split X).isKarEquiv_relDuality (Glue.coneIdem_idem X) (Glue.pU_idem _ X (Xn X))
      X.pD_idem (hi X) (jD_kar X) (X.union (Xn X)).φ (jD_union_jD X) (hc X)
      (X.union (Xn X)).dualHom_p_comp_φ _ (fun _ _ ↦ rfl) ?_
    rw [lam_eq]
    exact X.poincare

end Double

variable [Linear ℚ V] in

theorem PairOn.nullCobordant_union_neg {R : LTheory.SymPoincare J N} (X : LTheory.PairOn R) :
    LTheory.NullCobordant (X.union X.toPair.neg.toPairOn) :=
  ⟨Double.doublePair X, rfl⟩

theorem Lconc.cls_union_neg_self {A : LTheory.InvCat} {N : ℤ} {R : LTheory.SymPoincare A.inv N} (X : LTheory.PairOn R) :
    LTheory.Lconc.cls (X.union X.toPair.neg.toPairOn) = 0 :=
  LTheory.Lconc.cls_eq_zero X.nullCobordant_union_neg

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRelTrans
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V]

namespace Union

variable {B : LTheory.SymPoincare J N} (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg)

lemma star_sndX_XIsoOfEq {A' B' : ChainComplex V ℤ} (j : A' ⟶ B') {k k' : ℤ} (h : k = k') :
    J.star (sndX j k) ≫ ((LTheory.cone j).XIsoOfEq h).hom = (B'.XIsoOfEq h).hom ≫ J.star (sndX j k') := by
  subst h; simp

lemma star_sndX_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {A' B' : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} A' B') {k k' : ℤ} (h : Eq.{1} k k') {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) k') Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} B' h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j k')) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Union.star_sndX_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_XIsoOfEq {A' B' : ChainComplex V ℤ} (j : A' ⟶ B') {m k k' : ℤ} (h : k = k')
    (hk : (ComplexShape.down ℤ).Rel k m) (hk' : (ComplexShape.down ℤ).Rel k' m) :
    J.star (fstX j k m hk) ≫ ((LTheory.cone j).XIsoOfEq h).hom = J.star (fstX j k' m hk') := by
  subst h; simp

lemma star_fstX_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {A' B' : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} A' B') {m k k' : ℤ} (h : Eq.{1} k k') (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k m) (hk' : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k' m) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) k') Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j k m hk)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j k' m hk')) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Union.star_fstX_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sumSnd_XIsoOfEq {C D : ChainComplex V ℤ} (b : ∀ r, BinaryBicone (C.X r) (D.X r))
    {k k' : ℤ} (h : k = k') :
    J.star ((LTheory.sumSnd b).f k) ≫ ((LTheory.sumComplex b).XIsoOfEq h).hom =
      (D.XIsoOfEq h).hom ≫ J.star ((LTheory.sumSnd b).f k') := by
  subst h; simp

lemma star_sumSnd_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {k k' : ℤ} (h : Eq.{1} k k') {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b k')) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.sumComplex.{_lu0, _lu1} b) h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} D h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) k')) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Union.star_sumSnd_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma isStrictSymm_a' :
    LTheory.IsStrictSymm J N (Compression.dualHom J N (Glue.a' (σ B) X Y) ≫ (LTheory.zeroP : LTheory.SymPoincare J N).φ ≫
      Glue.a' (σ B) X Y) := (LTheory.zeroP : LTheory.SymPoincare J N).symm.conj _

def THns : Homotopy (Compression.dualHom J N (Glue.a' (σ B) X Y) ≫ (LTheory.zeroP : LTheory.SymPoincare J N).φ ≫
    Glue.a' (σ B) X Y) 0 :=
  LTheory.homotopyCongr (LTheory.transposeHomotopy J N (Glue.Hns (σ B) X Y)) (isStrictSymm_a' X Y)
    transposeHom_zero

lemma THns_hom (a b : ℤ) : (THns X Y).hom a b =
    (Glue.HW (σ B) X Y).hom a b + ((LTheory.transposeHomotopy J N (Glue.G (σ B) X Y)).hom a b +
      (Glue.HY (σ B) X Y).hom a b) := by
  erw [THns, homotopyCongr_hom, Glue.transposeHomotopy_Hns_hom]

lemma THns_kar (r r' : ℤ) :
    (Compression.dualHom J N (Glue.pU (σ B) X Y)).f r ≫ (THns X Y).hom r r' ≫ (Glue.pU (σ B) X Y).f r' =
      (THns X Y).hom r r' := by
  have h := congrFun (congrFun (transposeHomFamily_conjMap (J := J) (N := N)
    (Glue.pU (σ B) X Y) (Glue.Hns (σ B) X Y).hom) r) r'
  have e : (fun i k ↦ (Compression.dualHom J N (Glue.pU (σ B) X Y)).f i ≫ (Glue.Hns (σ B) X Y).hom i k ≫
      (Glue.pU (σ B) X Y).f k) = (Glue.Hns (σ B) X Y).hom :=
    funext₂ (Glue.Hns_kar (σ B) X Y)
  rw [e] at h
  erw [THns, homotopyCongr_hom, transposeHomotopy_hom]
  exact h.symm

variable [Linear ℚ V]

abbrev diffT : Compression.dualComplex J (N + 1) (Glue.U (σ B) X Y) ⟶ Glue.U (σ B) X Y :=
  LTheory.relTopDiff (Glue.δφZ (σ B) X Y) (THns X Y)

abbrev unionφ : Compression.dualComplex J (N + 1) (Glue.U (σ B) X Y) ⟶ Glue.U (σ B) X Y := (X.union Y).φ

abbrev phiT : Compression.dualComplex J (N + 1) (Glue.U (σ B) X Y) ⟶ Glue.U (σ B) X Y :=
  unionφ X Y - diffT X Y

@[simp]
lemma phiT_f (r : ℤ) : (phiT X Y).f r = LTheory.relTop (THns X Y) r := by
  simp [phiT, unionφ, union_φ_f]

def L (i k : ℤ) : (Compression.dualComplex J N (Glue.U (σ B) X Y)).X i ⟶ (Glue.U (σ B) X Y).X k :=
  (1 / 2 : ℚ) • LTheory.conjL (-B.φ) (Glue.K' (σ B) X Y) i k

lemma δφZ_sub_THns (i i₀ i₁ i₂ : ℤ) (h₀ : i₀ + 1 = i) (h₁ : i + 1 = i₁) (h₂ : i₁ + 1 = i₂) :
    (Glue.δφZ (σ B) X Y).hom i i₁ - (THns X Y).hom i i₁ =
      L X Y i i₂ ≫ (Glue.U (σ B) X Y).d i₂ i₁ -
        (Compression.dualComplex J N (Glue.U (σ B) X Y)).d i i₀ ≫ L X Y i₀ i₁ := by
  have h : (Glue.G (σ B) X Y).hom i i₁ - (LTheory.transposeHomotopy J N (Glue.G (σ B) X Y)).hom i i₁ =
      LTheory.conjL (-B.φ) (Glue.K' (σ B) X Y) i i₂ ≫ (Glue.U (σ B) X Y).d i₂ i₁ -
        (Compression.dualComplex J N (Glue.U (σ B) X Y)).d i i₀ ≫ LTheory.conjL (-B.φ) (Glue.K' (σ B) X Y) i₀ i₁ :=
    conjHomotopy_sub_transpose (-B.φ) (Glue.K' (σ B) X Y) B.symm.neg i i₀ i₁ i₂ h₀ h₁ h₂
  rw [δφZ_hom, THns_hom, Glue.Hns_hom, Glue.transposeHomotopy_Hns_hom, L, L, Linear.smul_comp,
    Linear.comp_smul, ← smul_sub, ← h]
  module

def diffTHomotopy : Homotopy (diffT X Y) 0 :=
  LTheory.relTopDiffHomotopy _ _ (L X Y) (δφZ_sub_THns X Y)

def unionPhiTHomotopy : Homotopy (X.union Y).φ (phiT X Y) :=
  LTheory.homotopyCongr ((diffTHomotopy X Y).add (Homotopy.refl (phiT X Y)))
    (by erw [phiT, unionφ, add_sub_cancel]) (zero_add _)

lemma unionPhiTHomotopy_hom (r r' : ℤ) (h : (ComplexShape.down ℤ).Rel r' r) :
    (unionPhiTHomotopy X Y).hom r r' =
      ((Glue.U (σ B) X Y).XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫
        L X Y (r - 1) r' := by
  have h' : r + 1 = r' := h
  erw [unionPhiTHomotopy, homotopyCongr_hom, Homotopy.add_hom, diffTHomotopy, LTheory.relTopDiffHomotopy, homotopyCongr_hom, Homotopy.nullHomotopy'_hom, Homotopy.refl_hom, add_zero, dif_pos h]

lemma THns_kar_left (r r' : ℤ) :
    (Compression.dualHom J N (Glue.pU (σ B) X Y)).f r ≫ (THns X Y).hom r r' = (THns X Y).hom r r' := by
  conv_lhs => rw [← THns_kar]
  rw [← assoc, ← comp_f, ← dualHom_comp, Glue.pU_idem, THns_kar]

lemma phiT_kar : Compression.dualHom J (N + 1) (Glue.pU (σ B) X Y) ≫ phiT X Y = phiT X Y := by
  ext r
  simp only [comp_f, dualHom_f, phiT_f, LTheory.relTop]
  rw [star_f_XIsoOfEq_assoc, ← dualHom_f, THns_kar_left]

def π : Glue.U (σ B) X Y ⟶ LTheory.cone X.j :=
  LTheory.coneMap B.p (LTheory.sumFst (Glue.bS X Y) ≫ X.pD) (by simp [Glue.u, β_eq, Glue.jY, add_comp])

@[simp]
lemma ιW_f_sumFst_f (r : ℤ) : (Glue.ιW (σ B) X Y).f r ≫ sndX (Glue.u (σ B) X Y) r ≫
    (LTheory.sumFst (Glue.bS X Y)).f r = 𝟙 _ := by
  simp

lemma phiT_comp_π : phiT X Y ≫ π X Y =
    Compression.dualHom J (N + 1) (Glue.ιW (σ B) X Y) ≫ LTheory.transposeHom J (N + 1) (LTheory.relDuality X.δφ) := by
  have hφ : B.φ ≫ B.p = B.φ := B.φ_comp_p
  have hφ' (m : ℤ) : B.φ.f m ≫ B.p.f m = B.φ.f m := by rw [← comp_f, hφ]
  ext r
  have hrel : (ComplexShape.down ℤ).Rel r (r - 1) := down_rel_pred r
  apply ext_to_X X.j r (r - 1) hrel
  · rw [comp_f, assoc, comp_f, assoc, transposeHom_relDuality_f_fstX _ B.symm, π, coneMap_f_fstX]
    simp only [phiT_f, LTheory.relTop, THns_hom, assoc, add_comp, comp_add, Union.HW_hom, Union.HY_hom,
      Union.TG_hom, Glue.ιW_f_fstX_assoc, Glue.ιY_f_fstX_assoc, comp_zero, zero_comp, zero_add,
      add_zero, neg_neg,
      K'_hom_eq _ _ _ _ hrel, inlX_fstX_assoc, neg_f_apply, neg_comp, Glue.c', comp_f,
      comp_neg, neg_zero, hφ', dualHom_f, Glue.β', β_f, J.star_comp, dualHom_f]
    rw [star_f_XIsoOfEq_assoc (Glue.ιW (σ B) X Y) (by omega : N + 1 - r = N - (r - 1))]
  · rw [comp_f, assoc, comp_f, assoc, transposeHom_relDuality_f_sndX _ X.symm, π, coneMap_f_sndX]
    simp only [phiT_f, LTheory.relTop, THns_hom, assoc, add_comp, comp_add, Union.HW_hom, Union.HY_hom,
      Union.TG_hom, Glue.ιW_f_sndX_assoc, Glue.ιY_f_sndX_assoc, comp_zero, zero_add, add_zero,
      K'_hom_eq _ _ _ _ hrel, inlX_sndX_assoc, zero_comp, neg_f_apply, neg_comp, Glue.c',
      comp_f, comp_neg, neg_zero, dualHom_f, sumFst_f, BinaryBiproduct.bicone_fst,
      biprod.inl_fst_assoc, biprod.inr_fst_assoc, LTheory.PairOn.δφ_kar]
    rw [star_f_XIsoOfEq_assoc (Glue.ιW (σ B) X Y) (by omega : N + 1 - r = N - (r - 1)),
      Double.δφ_pD]

@[simp]
lemma star_snd_star_sndX_star_ιW (m : ℤ) :
    J.star ((LTheory.sumSnd (Glue.bS X Y)).f m) ≫ J.star (sndX (Glue.u (σ B) X Y) m) ≫
      J.star ((Glue.ιW (σ B) X Y).f m) = 0 := by
  rw [← J.star_comp, ← J.star_comp, assoc, Glue.ιW_f_sndX_assoc]
  simp

@[simp] lemma star_snd_star_sndX_star_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} X Y)) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m)) h))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Union.star_snd_star_sndX_star_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_snd_star_sndX_star_ιY (m : ℤ) :
    J.star ((LTheory.sumSnd (Glue.bS X Y)).f m) ≫ J.star (sndX (Glue.u (σ B) X Y) m) ≫
      J.star ((Glue.ιY (σ B) X Y).f m) = 𝟙 _ := by
  rw [← J.star_comp, ← J.star_comp, assoc, Glue.ιY_f_sndX_assoc]
  simp

@[simp] lemma star_snd_star_sndX_star_ιY_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Y) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} X Y)) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m)) h))) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Union.star_snd_star_sndX_star_ιY.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_snd_star_sndX_star_inlX (a m : ℤ) (h : (ComplexShape.down ℤ).Rel m a) :
    J.star ((LTheory.sumSnd (Glue.bS X Y)).f m) ≫ J.star (sndX (Glue.u (σ B) X Y) m) ≫
      J.star (inlX (Glue.u (σ B) X Y) a m h) = 0 := by
  rw [LTheory.cone.star_sndX_inlX, comp_zero]

@[simp] lemma star_snd_star_sndX_star_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (a m : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) m a) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) a) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} X Y)) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) a m h)) h_1))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Union.star_snd_star_sndX_star_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fstX_star_ιW (m a : ℤ) (h : (ComplexShape.down ℤ).Rel m a) :
    J.star (fstX (Glue.u (σ B) X Y) m a h) ≫ J.star ((Glue.ιW (σ B) X Y).f m) = 0 := by
  rw [← J.star_comp, Glue.ιW_f_fstX, J.star_zero]

@[simp] lemma star_fstX_star_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m a : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) m a) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m a h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Union.star_fstX_star_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fstX_star_ιY (m a : ℤ) (h : (ComplexShape.down ℤ).Rel m a) :
    J.star (fstX (Glue.u (σ B) X Y) m a h) ≫ J.star ((Glue.ιY (σ B) X Y).f m) = 0 := by
  rw [← J.star_comp, Glue.ιY_f_fstX, J.star_zero]

@[simp] lemma star_fstX_star_ιY_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m a : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) m a) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Y) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m a h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) X Y) m)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Union.star_fstX_star_ιY.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_phiT (r : ℤ) :
    J.star ((LTheory.sumSnd (Glue.bS X Y)).f (N + 1 - r)) ≫ J.star (sndX (Glue.u (σ B) X Y) (N + 1 - r)) ≫
      (phiT X Y).f r = LTheory.relTop Y.δφ r ≫ (Glue.ιY (σ B) X Y).f r := by
  have hk : N + 1 - r = N - (r - 1) := by omega
  have h₂ : (ComplexShape.down ℤ).Rel (N - (r - 1)) (N - r) := by simp; omega
  simp only [phiT_f, LTheory.relTop]
  rw [star_sndX_XIsoOfEq_assoc _ hk, star_sumSnd_XIsoOfEq_assoc _ hk]
  simp only [THns_hom, comp_add, Union.HW_hom, Union.HY_hom, Union.TG_hom, dualHom_f,
    Glue.β', comp_f, J.star_comp, assoc, star_snd_star_sndX_star_ιW_assoc,
    star_snd_star_sndX_star_ιY_assoc, dualHomotopy_hom, K'_hom_eq _ _ _ _ h₂,
    Linear.comp_units_smul, Linear.units_smul_comp, star_snd_star_sndX_star_inlX_assoc,
    zero_comp, smul_zero, zero_add, add_zero, id_comp]

lemma star_fstX_phiT (r : ℤ) :
    J.star (fstX (Glue.u (σ B) X Y) (N + 1 - r) (N - r) (down_rel_sub N r)) ≫ (phiT X Y).f r =
      r.negOnePow • (B.φ.f r ≫ Y.j.f r ≫ (Glue.ιY (σ B) X Y).f r) := by
  have hk : N + 1 - r = N - (r - 1) := by omega
  have h₂ : (ComplexShape.down ℤ).Rel (N - (r - 1)) (N - r) := by simp; omega
  simp only [phiT_f, LTheory.relTop]
  rw [star_fstX_XIsoOfEq_assoc _ hk _ h₂]
  simp only [THns_hom, comp_add, Union.HW_hom, Union.HY_hom, Union.TG_hom, dualHom_f,
    Glue.β', comp_f, J.star_comp, assoc, star_fstX_star_ιW_assoc, star_fstX_star_ιY_assoc,
    dualHomotopy_hom, K'_hom_eq _ _ _ _ h₂, Linear.comp_units_smul, Linear.units_smul_comp,
    LTheory.cone.star_fstX_inlX_assoc, zero_add, add_zero, neg_f_apply, neg_comp, comp_neg, neg_neg,
    Glue.c', Glue.jY_f, sub_add_cancel, zero_comp, neg_zero]

end Union

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRelTurn
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V]

namespace UTurn

open Union

variable {B : LTheory.SymPoincare J N} (b : ∀ r, BinaryBicone (B.C.X r) (B.C.X r))

abbrev Q : LTheory.SymPoincare J N := B.sum B.neg b

variable (Z : LTheory.PairOn B.neg)

abbrev Zn : LTheory.PairOn B.neg.neg := Z.toPair.neg.toPairOn

def kZ : B.C ⟶ Z.D := Z.j

lemma sum_neg_φ : (B.neg.sum B.neg.neg b).φ = (Q b).neg.φ := by
  simp [LTheory.SymPoincare.sum, comp_add, add_comp, neg_add]
  abel

omit [HasFiniteBiproducts V] in
lemma relDuality_congr {C D : ChainComplex V ℤ} {j : C ⟶ D} {φ₁ φ₂ : Compression.dualComplex J N C ⟶ C}
    (h : φ₁ = φ₂) (H : Homotopy (Compression.dualHom J N j ≫ φ₁ ≫ j) 0)
    (e : Compression.dualHom J N j ≫ φ₁ ≫ j = Compression.dualHom J N j ≫ φ₂ ≫ j) :
    LTheory.relDuality (LTheory.homotopyCongr H e rfl) = LTheory.relDuality H := by
  subst h; rfl

abbrev uturn : LTheory.PairOn (Q b).neg where
  D := PairSum.D Z (Zn Z)
  pD := PairSum.pD Z (Zn Z)
  pD_idem := PairSum.pD_idem Z (Zn Z)
  support := PairSum.pD_support Z (Zn Z)
  j := PairSum.j Z (Zn Z) b
  j_kar := PairSum.j_kar Z (Zn Z) b
  δφ := LTheory.homotopyCongr (PairSum.δφ Z (Zn Z) b) (by rw [sum_neg_φ]) rfl
  δφ_kar := PairSum.δφ_kar Z (Zn Z) b
  symm := PairSum.δφ_symm Z (Zn Z) b
  poincare := (PairSum.poincare Z (Zn Z) b).of_eq (relDuality_congr (sum_neg_φ b) _ _).symm

variable [Linear ℚ V]

def cJ : (Q b).C ⟶ B.C := LTheory.sumFst b ≫ B.p + LTheory.sumSnd b ≫ B.p

abbrev cyl : LTheory.PairOn (Q b).neg where
  D := B.C
  pD := B.p
  pD_idem := B.p_idem
  support := ((LTheory.SymPoincare.HomotopyIsometry.refl B).cylinder b).neg.toPairOn.support
  j := cJ b
  j_kar := ((LTheory.SymPoincare.HomotopyIsometry.refl B).cylinder b).neg.toPairOn.j_kar
  δφ := ((LTheory.SymPoincare.HomotopyIsometry.refl B).cylinder b).neg.toPairOn.δφ
  δφ_kar := ((LTheory.SymPoincare.HomotopyIsometry.refl B).cylinder b).neg.toPairOn.δφ_kar
  symm := ((LTheory.SymPoincare.HomotopyIsometry.refl B).cylinder b).neg.toPairOn.symm
  poincare := ((LTheory.SymPoincare.HomotopyIsometry.refl B).cylinder b).neg.toPairOn.poincare

lemma cyl_j : (cyl b).j = cJ b := rfl

lemma cyl_pD : (cyl b).pD = B.p := rfl

lemma cyl_δφ_hom (a c : ℤ) : (cyl b).δφ.hom a c = 0 := by
  change (-1 : ℤ) • ((LTheory.SymPoincare.HomotopyIsometry.refl B).cylδφ b).hom a c = 0
  rw [LTheory.SymPoincare.HomotopyIsometry.cylδφ_hom]
  simp [LTheory.SymPoincare.HomotopyIsometry.cylHomotopy, symmHomotopy_hom, LTheory.karHomotopy,
    LTheory.transposeHomFamily, Homotopy.ofEq, Homotopy.compRight]

variable {b} (X : LTheory.PairOn (Q b))

abbrev Ua : LTheory.SymPoincare J (N + 1) where
  C := Glue.U (σ (Q b)) X (uturn b Z)
  p := Glue.pU (σ (Q b)) X (uturn b Z)
  p_idem := (X.union (uturn b Z)).p_idem
  support := (X.union (uturn b Z)).support
  φ := (X.union (uturn b Z)).φ
  φ_kar := (X.union (uturn b Z)).φ_kar
  symm := (X.union (uturn b Z)).symm
  poincare := (X.union (uturn b Z)).poincare

abbrev Ub : LTheory.SymPoincare J (N + 1) where
  C := Glue.U (σ (Q b)) X (cyl b)
  p := Glue.pU (σ (Q b)) X (cyl b)
  p_idem := (X.union (cyl b)).p_idem
  support := (X.union (cyl b)).support
  φ := (X.union (cyl b)).φ
  φ_kar := (X.union (cyl b)).φ_kar
  symm := (X.union (cyl b)).symm
  poincare := (X.union (cyl b)).poincare

abbrev bW (r : ℤ) : BinaryBicone (X.D.X r) (Z.D.X r) := BinaryBiproduct.bicone _ _

abbrev SW : ChainComplex V ℤ := LTheory.sumComplex (bW Z X)

def w : (Q b).C ⟶ SW Z X :=
  Glue.β (σ (Q b)) X ≫ LTheory.sumInl (bW Z X) + (cJ b ≫ kZ Z) ≫ LTheory.sumInr (bW Z X)

abbrev W' : ChainComplex V ℤ := LTheory.cone (w Z X)

def pSW : SW Z X ⟶ SW Z X :=
  LTheory.sumFst (bW Z X) ≫ X.pD ≫ LTheory.sumInl (bW Z X) + LTheory.sumSnd (bW Z X) ≫ Z.pD ≫ LTheory.sumInr (bW Z X)

@[simp]
lemma B_p_kZ : B.p ≫ kZ Z = kZ Z := Z.p_comp_j

@[simp] lemma B_p_kZ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.B_p_kZ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma kZ_pD : kZ Z ≫ Z.pD = kZ Z := Z.j_comp_pD

@[simp] lemma kZ_pD_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Z) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.kZ_pD.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma B_p_kZ_f (r : ℤ) : B.p.f r ≫ (kZ Z).f r = (kZ Z).f r := by rw [← comp_f, B_p_kZ]

@[simp] lemma B_p_kZ_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (r : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) r) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.B_p_kZ_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma kZ_pD_f (r : ℤ) : (kZ Z).f r ≫ Z.pD.f r = (kZ Z).f r := by rw [← comp_f, kZ_pD]

@[simp] lemma kZ_pD_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (r : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) r) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Z) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.kZ_pD_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma Qp_cJ : (Q b).p ≫ cJ b = cJ b := by
  simp [cJ, LTheory.SymPoincare.sum, add_comp, comp_add]

lemma Qp_cJ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) (HSFormal.LTheory.sumInl.{_lu0, _lu1} b))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.cJ.{_lu0, _lu1} b) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.cJ.{_lu0, _lu1} b) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.Qp_cJ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma w_comm : (Q b).p ≫ w Z X = w Z X ≫ pSW Z X := by
  have h₁ : (Q b).p ≫ Glue.β (σ (Q b)) X = Glue.β (σ (Q b)) X := by
    rw [β_eq, ← assoc, (Q b).p_idem]
  have h₂ : Glue.β (σ (Q b)) X ≫ X.pD = Glue.β (σ (Q b)) X := by rw [β_eq, assoc, X.j_comp_pD]
  rw [w, comp_add, reassoc_of% h₁, assoc (cJ b), Qp_cJ_assoc]
  simp only [comp_add, add_comp, assoc, pSW, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
    reassoc_of% h₁, reassoc_of% h₂, Qp_cJ_assoc, kZ_pD_assoc]

abbrev pW : W' Z X ⟶ W' Z X := LTheory.coneMap (Q b).p (pSW Z X) (w_comm Z X)

def sndD : PairSum.D Z (Zn Z) ⟶ Z.D := LTheory.sumSnd (PairSum.bD Z (Zn Z))

def fold : PairSum.D Z (Zn Z) ⟶ Z.D := (LTheory.sumFst (PairSum.bD Z (Zn Z)) + sndD Z) ≫ Z.pD

@[simp]
lemma inl_fold : LTheory.sumInl (PairSum.bD Z (Zn Z)) ≫ fold Z = Z.pD := by
  simp [fold, sndD]

@[simp]
lemma inr_fold : LTheory.sumInr (PairSum.bD Z (Zn Z)) ≫ fold Z = Z.pD := by
  simp [fold, sndD]

@[simp]
lemma inl_fold_f (r : ℤ) : (LTheory.sumInl (PairSum.bD Z (Zn Z))).f r ≫ (fold Z).f r = Z.pD.f r := by
  rw [← comp_f, inl_fold]

@[simp]
lemma inr_fold_f (r : ℤ) : (LTheory.sumInr (PairSum.bD Z (Zn Z))).f r ≫ (fold Z).f r = Z.pD.f r := by
  rw [← comp_f, inr_fold]

lemma j_fold : (uturn b Z).j ≫ fold Z = cJ b ≫ kZ Z := by
  have h : B.p ≫ Z.j = Z.j := Z.p_comp_j
  simp [uturn, PairSum.j, cJ, kZ, add_comp, comp_add, h]

def na : Glue.S X (uturn b Z) ⟶ SW Z X :=
  LTheory.sumFst (Glue.bS X (uturn b Z)) ≫ X.pD ≫ LTheory.sumInl (bW Z X) +
    LTheory.sumSnd (Glue.bS X (uturn b Z)) ≫ fold Z ≫ LTheory.sumInr (bW Z X)

def nb : Glue.S X (cyl b) ⟶ SW Z X :=
  LTheory.sumFst (Glue.bS X (cyl b)) ≫ X.pD ≫ LTheory.sumInl (bW Z X) +
    LTheory.sumSnd (Glue.bS X (cyl b)) ≫ kZ Z ≫ LTheory.sumInr (bW Z X)

lemma β_pD : Glue.β (σ (Q b)) X ≫ X.pD = Glue.β (σ (Q b)) X := by rw [β_eq, assoc, X.j_comp_pD]

lemma Qp_β : (Q b).p ≫ Glue.β (σ (Q b)) X = Glue.β (σ (Q b)) X := by
  rw [β_eq, ← assoc, (Q b).p_idem]

lemma Qp_w : (Q b).p ≫ w Z X =
    Glue.β (σ (Q b)) X ≫ LTheory.sumInl (bW Z X) + cJ b ≫ kZ Z ≫ LTheory.sumInr (bW Z X) := by
  rw [w, comp_add, reassoc_of% (Qp_β X), assoc (cJ b), Qp_cJ_assoc]

lemma na_comm : (Q b).p ≫ w Z X = Glue.u (σ (Q b)) X (uturn b Z) ≫ na Z X := by
  rw [Qp_w]
  simp only [Glue.u, na, comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
    reassoc_of% (Qp_β X), reassoc_of% (β_pD X), Qp_cJ_assoc, Glue.jY]
  rw [← assoc (uturn b Z).j, j_fold, assoc]

lemma nb_comm : (Q b).p ≫ w Z X = Glue.u (σ (Q b)) X (cyl b) ≫ nb Z X := by
  rw [Qp_w]
  simp only [Glue.u, nb, comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
    reassoc_of% (Qp_β X), reassoc_of% (β_pD X), Qp_cJ_assoc, Glue.jY, cyl_j]

def fa : Glue.U (σ (Q b)) X (uturn b Z) ⟶ W' Z X := LTheory.coneMap (Q b).p (na Z X) (na_comm Z X)

def fb : Glue.U (σ (Q b)) X (cyl b) ⟶ W' Z X := LTheory.coneMap (Q b).p (nb Z X) (nb_comm Z X)

lemma pS_na : Glue.pS X (uturn b Z) ≫ na Z X ≫ pSW Z X = na Z X := by
  ext r : 1
  apply biprod.hom_ext'
  · simp [Glue.pS, na, pSW]
  · simp only [Glue.pS, na, pSW, comp_f, add_f_apply, comp_add, add_comp, assoc]
    apply biprod.hom_ext' <;>
      simp [uturn, fold, sndD, PairSum.pD, comp_add, add_comp]

lemma pS_nb : Glue.pS X (cyl b) ≫ nb Z X ≫ pSW Z X = nb Z X := by
  ext r : 1
  apply biprod.hom_ext' <;> simp [Glue.pS, nb, pSW, cyl_pD]

lemma fa_kar : Glue.pU (σ (Q b)) X (uturn b Z) ≫ fa Z X ≫ pW Z X = fa Z X := by
  simp only [fa, coneMap_comp]
  exact coneMap_ext' _ _ (by simp) (pS_na Z X)

lemma fb_kar : Glue.pU (σ (Q b)) X (cyl b) ≫ fb Z X ≫ pW Z X = fb Z X := by
  simp only [fb, coneMap_comp]
  exact coneMap_ext' _ _ (by simp) (pS_nb Z X)

def Kw (x y : ℤ) : (Q b).C.X x ⟶ (W' Z X).X y :=
  if h : (ComplexShape.down ℤ).Rel y x then (Q b).p.f x ≫ inlX (w Z X) x y h else 0

lemma K'_fa (x y : ℤ) :
    (Glue.K' (σ (Q b)) X (uturn b Z)).hom x y ≫ (fa Z X).f y = Kw Z X x y := by
  by_cases h : (ComplexShape.down ℤ).Rel y x
  · rw [K'_hom_eq _ _ _ _ h, Kw, dif_pos h, fa, inlX_coneMap_f]
  · rw [K'_hom_eq_zero _ _ _ _ h, Kw, dif_neg h, zero_comp]

lemma K'_fb (x y : ℤ) :
    (Glue.K' (σ (Q b)) X (cyl b)).hom x y ≫ (fb Z X).f y = Kw Z X x y := by
  by_cases h : (ComplexShape.down ℤ).Rel y x
  · rw [K'_hom_eq _ _ _ _ h, Kw, dif_pos h, fb, inlX_coneMap_f]
  · rw [K'_hom_eq_zero _ _ _ _ h, Kw, dif_neg h, zero_comp]

abbrev ιX : X.D ⟶ W' Z X := LTheory.sumInl (bW Z X) ≫ inr (w Z X)

abbrev ιZ : Z.D ⟶ W' Z X := LTheory.sumInr (bW Z X) ≫ inr (w Z X)

lemma ιW_fa : Glue.ιW (σ (Q b)) X (uturn b Z) ≫ fa Z X = X.pD ≫ ιX Z X := by
  rw [Glue.ιW, assoc, fa, Glue.inr_coneMap, ← assoc, na]
  simp

lemma ιW_fb : Glue.ιW (σ (Q b)) X (cyl b) ≫ fb Z X = X.pD ≫ ιX Z X := by
  rw [Glue.ιW, assoc, fb, Glue.inr_coneMap, ← assoc, nb]
  simp

lemma ιY_fa : Glue.ιY (σ (Q b)) X (uturn b Z) ≫ fa Z X = fold Z ≫ ιZ Z X := by
  rw [Glue.ιY, assoc, fa, Glue.inr_coneMap, ← assoc, na]
  simp

lemma ιY_fb : Glue.ιY (σ (Q b)) X (cyl b) ≫ fb Z X = kZ Z ≫ ιZ Z X := by
  rw [Glue.ιY, assoc, fb, Glue.inr_coneMap, ← assoc, nb]
  simp

lemma β'_fa : Glue.β' (σ (Q b)) X (uturn b Z) ≫ fa Z X = Glue.β (σ (Q b)) X ≫ ιX Z X := by
  rw [Glue.β', assoc, ιW_fa, ← assoc, β_pD]

lemma β'_fb : Glue.β' (σ (Q b)) X (cyl b) ≫ fb Z X = Glue.β (σ (Q b)) X ≫ ιX Z X := by
  rw [Glue.β', assoc, ιW_fb, ← assoc, β_pD]

lemma c'_fa : Glue.c' (σ (Q b)) X (uturn b Z) ≫ fa Z X = cJ b ≫ kZ Z ≫ ιZ Z X := by
  rw [Glue.c', assoc, ιY_fa, Glue.jY, ← assoc, j_fold, assoc]

lemma c'_fb : Glue.c' (σ (Q b)) X (cyl b) ≫ fb Z X = cJ b ≫ kZ Z ≫ ιZ Z X := by
  rw [Glue.c', assoc, ιY_fb, Glue.jY, cyl_j]

@[simp]
lemma star_fold_star_inl (m : ℤ) : J.star ((fold Z).f m) ≫
    J.star ((LTheory.sumInl (PairSum.bD Z (Zn Z))).f m) = J.star (Z.pD.f m) := by
  rw [← J.star_comp, inl_fold_f]

@[simp] lemma star_fold_star_inl_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fold.{_lu0, _lu1} Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} (HSFormal.LTheory.PairSum.bD.{_lu0, _lu1} Z (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z))) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Z) m)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fold_star_inl.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fold_star_inr (m : ℤ) : J.star ((fold Z).f m) ≫
    J.star ((LTheory.sumInr (PairSum.bD Z (Zn Z))).f m) = J.star (Z.pD.f m) := by
  rw [← J.star_comp, inr_fold_f]

@[simp] lemma star_fold_star_inr_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z)) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fold.{_lu0, _lu1} Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} (HSFormal.LTheory.PairSum.bD.{_lu0, _lu1} Z (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z))) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Z) m)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fold_star_inr.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma fold_δφ_fold (x y : ℤ) :
    J.star ((fold Z).f (N - x)) ≫ (uturn b Z).δφ.hom x y ≫ (fold Z).f y = 0 := by
  simp only [uturn, homotopyCongr_hom, PairSum.δφ_hom, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, dualHom_f, comp_add, add_comp, assoc, inl_fold_f, inr_fold_f,
    star_fold_star_inl_assoc, star_fold_star_inr_assoc, Double.Xn_δφ_hom, homotopyCongr_hom, Homotopy.smul_hom, neg_one_zsmul, neg_comp, comp_neg,
    Double.star_pD_δφ_pD]
  exact add_neg_cancel _

section Push

variable {U : ChainComplex V ℤ} (f : U ⟶ W' Z X)

end Push

@[simp]
lemma ιW_f_fa_f (m : ℤ) : (Glue.ιW (σ (Q b)) X (uturn b Z)).f m ≫ (fa Z X).f m =
    (X.pD ≫ ιX Z X).f m := by rw [← comp_f, ιW_fa]

@[simp]
lemma ιW_f_fb_f (m : ℤ) : (Glue.ιW (σ (Q b)) X (cyl b)).f m ≫ (fb Z X).f m =
    (X.pD ≫ ιX Z X).f m := by rw [← comp_f, ιW_fb]

@[simp]
lemma star_fa_star_ιW (m : ℤ) : J.star ((fa Z X).f m) ≫ J.star ((Glue.ιW (σ (Q b)) X (uturn b Z)).f m) =
    J.star ((X.pD ≫ ιX Z X).f m) := by rw [← J.star_comp, ιW_f_fa_f]

@[simp] lemma star_fa_star_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fa.{_lu0, _lu1} Z X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} X) (HSFormal.LTheory.UTurn.ιX.{_lu0, _lu1} Z X)) m)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fa_star_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fb_star_ιW (m : ℤ) : J.star ((fb Z X).f m) ≫ J.star ((Glue.ιW (σ (Q b)) X (cyl b)).f m) =
    J.star ((X.pD ≫ ιX Z X).f m) := by rw [← J.star_comp, ιW_f_fb_f]

@[simp] lemma star_fb_star_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} X) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fb.{_lu0, _lu1} Z X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.cyl.{_lu0, _lu1} b)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} X) (HSFormal.LTheory.UTurn.ιX.{_lu0, _lu1} Z X)) m)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fb_star_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιY_f_fa_f (m : ℤ) : (Glue.ιY (σ (Q b)) X (uturn b Z)).f m ≫ (fa Z X).f m =
    (fold Z).f m ≫ (ιZ Z X).f m := by rw [← comp_f, ιY_fa, comp_f]

@[simp]
lemma star_fa_star_ιY (m : ℤ) : J.star ((fa Z X).f m) ≫ J.star ((Glue.ιY (σ (Q b)) X (uturn b Z)).f m) =
    J.star ((ιZ Z X).f m) ≫ J.star ((fold Z).f m) := by rw [← J.star_comp, ιY_f_fa_f, J.star_comp]

@[simp] lemma star_fa_star_ιY_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fa.{_lu0, _lu1} Z X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.ιZ.{_lu0, _lu1} Z X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fold.{_lu0, _lu1} Z) m)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fa_star_ιY.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma K'_fa_f (x y : ℤ) :
    (Glue.K' (σ (Q b)) X (uturn b Z)).hom x y ≫ (fa Z X).f y = Kw Z X x y := K'_fa Z X x y

@[simp]
lemma K'_fb_f (x y : ℤ) :
    (Glue.K' (σ (Q b)) X (cyl b)).hom x y ≫ (fb Z X).f y = Kw Z X x y := K'_fb Z X x y

@[simp]
lemma star_fa_star_K' (x y : ℤ) : J.star ((fa Z X).f y) ≫
    J.star ((Glue.K' (σ (Q b)) X (uturn b Z)).hom x y) = J.star (Kw Z X x y) := by
  rw [← J.star_comp, K'_fa]

@[simp] lemma star_fa_star_K'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (x y : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b x)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fa.{_lu0, _lu1} Z X) y)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) x y)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HSFormal.LTheory.UTurn.Kw.{_lu0, _lu1} Z X x y)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fa_star_K'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fb_star_K' (x y : ℤ) : J.star ((fb Z X).f y) ≫
    J.star ((Glue.K' (σ (Q b)) X (cyl b)).hom x y) = J.star (Kw Z X x y) := by
  rw [← J.star_comp, K'_fb]

@[simp] lemma star_fb_star_K'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (x y : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b x)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fb.{_lu0, _lu1} Z X) y)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.cyl.{_lu0, _lu1} b)) x y)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HSFormal.LTheory.UTurn.Kw.{_lu0, _lu1} Z X x y)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fb_star_K'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma β'_f_fa_f (m : ℤ) : (Glue.β' (σ (Q b)) X (uturn b Z)).f m ≫ (fa Z X).f m =
    (Glue.β (σ (Q b)) X ≫ ιX Z X).f m := by rw [← comp_f, β'_fa]

@[simp]
lemma β'_f_fb_f (m : ℤ) : (Glue.β' (σ (Q b)) X (cyl b)).f m ≫ (fb Z X).f m =
    (Glue.β (σ (Q b)) X ≫ ιX Z X).f m := by rw [← comp_f, β'_fb]

@[simp]
lemma star_fa_star_c' (m : ℤ) : J.star ((fa Z X).f m) ≫ J.star ((Glue.c' (σ (Q b)) X (uturn b Z)).f m) =
    J.star ((cJ b ≫ kZ Z ≫ ιZ Z X).f m) := by rw [← J.star_comp, ← comp_f, c'_fa]

@[simp] lemma star_fa_star_c'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b m)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fa.{_lu0, _lu1} Z X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.c'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.cJ.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) (HSFormal.LTheory.UTurn.ιZ.{_lu0, _lu1} Z X))) m)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fa_star_c'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_fb_star_c' (m : ℤ) : J.star ((fb Z X).f m) ≫ J.star ((Glue.c' (σ (Q b)) X (cyl b)).f m) =
    J.star ((cJ b ≫ kZ Z ≫ ιZ Z X).f m) := by rw [← J.star_comp, ← comp_f, c'_fb]

@[simp] lemma star_fb_star_c'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b m)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fb.{_lu0, _lu1} Z X) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.c'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.cyl.{_lu0, _lu1} b)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.cJ.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) (HSFormal.LTheory.UTurn.ιZ.{_lu0, _lu1} Z X))) m)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_fb_star_c'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sandHns_eq (x y : ℤ) :
    (Compression.dualHom J N (fa Z X)).f x ≫ (Glue.Hns (σ (Q b)) X (uturn b Z)).hom x y ≫ (fa Z X).f y =
      (Compression.dualHom J N (fb Z X)).f x ≫ (Glue.Hns (σ (Q b)) X (cyl b)).hom x y ≫ (fb Z X).f y := by
  have hY : J.star ((fold Z).f (N - x)) ≫ (uturn b Z).δφ.hom x y ≫ (fold Z).f y ≫
      (ιZ Z X).f y = 0 := by rw [← assoc, ← assoc, assoc _ _ ((fold Z).f y), fold_δφ_fold,
        zero_comp]
  rw [Glue.Hns_hom, Glue.Hns_hom]
  simp only [HW_hom, HY_hom, G_hom, dualHom_f, comp_add, add_comp, assoc, dualHomotopy_hom,
    Linear.comp_units_smul, Linear.units_smul_comp, neg_f_apply, J.star_neg, neg_comp, comp_neg,
    star_fa_star_ιW_assoc, star_fb_star_ιW_assoc, ιW_f_fa_f, ιW_f_fb_f, star_fa_star_ιY_assoc,
    ιY_f_fa_f, hY, cyl_δφ_hom, zero_comp, comp_zero, star_fa_star_K'_assoc,
    star_fb_star_K'_assoc, β'_f_fa_f, β'_f_fb_f, K'_fa_f, K'_fb_f, star_fa_star_c'_assoc,
    star_fb_star_c'_assoc]
  erw [cyl_δφ_hom]; simp only [zero_comp, comp_zero]

lemma sandTHns_eq (x y : ℤ) :
    (Compression.dualHom J N (fa Z X)).f x ≫
        (LTheory.transposeHomotopy J N (Glue.Hns (σ (Q b)) X (uturn b Z))).hom x y ≫ (fa Z X).f y =
      (Compression.dualHom J N (fb Z X)).f x ≫
        (LTheory.transposeHomotopy J N (Glue.Hns (σ (Q b)) X (cyl b))).hom x y ≫ (fb Z X).f y := by
  have ha := congrFun (congrFun (transposeHomFamily_conjMap (J := J) (N := N) (fa Z X)
    (Glue.Hns (σ (Q b)) X (uturn b Z)).hom) x) y
  have hb := congrFun (congrFun (transposeHomFamily_conjMap (J := J) (N := N) (fb Z X)
    (Glue.Hns (σ (Q b)) X (cyl b)).hom) x) y
  have e : (fun i k ↦ (Compression.dualHom J N (fa Z X)).f i ≫ (Glue.Hns (σ (Q b)) X (uturn b Z)).hom i k ≫
      (fa Z X).f k) = fun i k ↦ (Compression.dualHom J N (fb Z X)).f i ≫
        (Glue.Hns (σ (Q b)) X (cyl b)).hom i k ≫ (fb Z X).f k := funext₂ (sandHns_eq Z X)
  rw [transposeHomotopy_hom, transposeHomotopy_hom, ← ha, ← hb, e]

variable [Linear ℚ V]

lemma sandδφZ_eq (x y : ℤ) :
    (Compression.dualHom J N (fa Z X)).f x ≫ (Glue.δφZ (σ (Q b)) X (uturn b Z)).hom x y ≫ (fa Z X).f y =
      (Compression.dualHom J N (fb Z X)).f x ≫ (Glue.δφZ (σ (Q b)) X (cyl b)).hom x y ≫ (fb Z X).f y := by
  rw [δφZ_hom, δφZ_hom, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul,
    add_comp, comp_add, add_comp, comp_add, sandHns_eq, sandTHns_eq]

lemma sandTH_eq (x y : ℤ) :
    (Compression.dualHom J N (fa Z X)).f x ≫ (THns X (uturn b Z)).hom x y ≫ (fa Z X).f y =
      (Compression.dualHom J N (fb Z X)).f x ≫ (THns X (cyl b)).hom x y ≫ (fb Z X).f y := by
  simp only [THns, homotopyCongr_hom]
  exact sandTHns_eq Z X x y

lemma fa_union_fa : Compression.dualHom J (N + 1) (fa Z X) ≫ (Ua Z X).φ ≫ fa Z X =
    Compression.dualHom J (N + 1) (fb Z X) ≫ (Ub X).φ ≫ fb Z X := by
  ext r
  simp only [comp_f, dualHom_f, LTheory.relTop, assoc]; erw [comp_f, comp_f, union_φ_f, union_φ_f]; simp only [LTheory.relTop]; erw [assoc, assoc]
  erw [star_f_XIsoOfEq_assoc, star_f_XIsoOfEq_assoc, ← dualHom_f, ← dualHom_f, sandδφZ_eq]

lemma fa_phiT_fa : Compression.dualHom J (N + 1) (fa Z X) ≫ phiT X (uturn b Z) ≫ fa Z X =
    Compression.dualHom J (N + 1) (fb Z X) ≫ phiT X (cyl b) ≫ fb Z X := by
  ext r
  simp only [comp_f, dualHom_f, phiT_f, LTheory.relTop, assoc]
  rw [star_f_XIsoOfEq_assoc, star_f_XIsoOfEq_assoc, ← dualHom_f, ← dualHom_f, sandTH_eq]

abbrev bb (r : ℤ) : BinaryBicone ((Ua Z X).C.X r) ((Ub X).neg.C.X r) := BinaryBiproduct.bicone _ _

abbrev bd : LTheory.SymPoincare J (N + 1) := (Ua Z X).sum (Ub X).neg (bb Z X)

def jj : (bd Z X).C ⟶ W' Z X := LTheory.sumFst (bb Z X) ≫ fa Z X + LTheory.sumSnd (bb Z X) ≫ fb Z X

@[simp]
lemma inl_jj : LTheory.sumInl (bb Z X) ≫ jj Z X = fa Z X := by simp [jj]

@[simp] lemma inl_jj_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.W'.{_lu0, _lu1} Z X) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.jj.{_lu0, _lu1} Z X) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.fa.{_lu0, _lu1} Z X) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.inl_jj.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inr_jj : LTheory.sumInr (bb Z X) ≫ jj Z X = fb Z X := by simp [jj]

@[simp] lemma inr_jj_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.W'.{_lu0, _lu1} Z X) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.jj.{_lu0, _lu1} Z X) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.fb.{_lu0, _lu1} Z X) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.inr_jj.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma jj_kar : (bd Z X).p ≫ jj Z X ≫ pW Z X = jj Z X := by
  have ha := fa_kar Z X
  have hb := fb_kar Z X
  simp only [LTheory.SymPoincare.sum, jj, comp_add, add_comp, assoc, sumInl_sumFst_assoc,
    sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
    add_zero, zero_add]
  rw [show (Ua Z X).p ≫ fa Z X ≫ pW Z X = fa Z X from ha,
    show (Ub X).neg.p ≫ fb Z X ≫ pW Z X = fb Z X from hb]

lemma jj_bd_jj : Compression.dualHom J (N + 1) (jj Z X) ≫ (bd Z X).φ ≫ jj Z X = 0 := by
  have h := fa_union_fa Z X
  simp only [LTheory.SymPoincare.sum, LTheory.SymPoincare.neg, comp_add, add_comp, assoc, inl_jj, inr_jj,
    neg_comp, comp_neg]
  rw [← assoc (Compression.dualHom J (N + 1) (jj Z X)), ← dualHom_comp, inl_jj,
    ← assoc (Compression.dualHom J (N + 1) (jj Z X)), ← dualHom_comp, inr_jj]
  erw [assoc ((X.union (uturn b Z)).φ), inl_jj, neg_comp, comp_neg, ← sub_eq_add_neg]
  exact sub_eq_zero.mpr h

def phiD : Compression.dualComplex J (N + 1) (bd Z X).C ⟶ (bd Z X).C :=
  Compression.dualHom J (N + 1) (LTheory.sumInl (bb Z X)) ≫ phiT X (uturn b Z) ≫ LTheory.sumInl (bb Z X) -
    Compression.dualHom J (N + 1) (LTheory.sumInr (bb Z X)) ≫ phiT X (cyl b) ≫ LTheory.sumInr (bb Z X)

lemma jj_phiD_jj : Compression.dualHom J (N + 1) (jj Z X) ≫ phiD Z X ≫ jj Z X = 0 := by
  have h := fa_phiT_fa Z X
  simp only [phiT, sub_comp, comp_sub, assoc] at h
  simp only [phiD, sub_comp, comp_sub, assoc]
  repeat rw [← assoc (Compression.dualHom J (N + 1) (jj Z X)), ← dualHom_comp]
  rw [inl_jj, inr_jj]
  exact sub_eq_zero.mpr h

end UTurn

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRelSplit
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V] [Linear ℚ V]

namespace UTurn

open Union

variable {B : LTheory.SymPoincare J N} {b : ∀ r, BinaryBicone (B.C.X r) (B.C.X r)} (Z : LTheory.PairOn B.neg)
  (X : LTheory.PairOn (Q b))

abbrev bB (r : ℤ) : BinaryBicone (Z.D.X r) (B.C.X r) := BinaryBiproduct.bicone _ _

abbrev SB : ChainComplex V ℤ := LTheory.sumComplex (bB Z)

abbrev bK (r : ℤ) : BinaryBicone (X.D.X r) ((SB Z).X r) := BinaryBiproduct.bicone _ _

abbrev SK : ChainComplex V ℤ := LTheory.sumComplex (bK Z X)

variable (b) in

def fstQ : (Q b).C ⟶ B.C := LTheory.sumFst b

variable (b) in

def vB : (Q b).C ⟶ SB Z := (fstQ b ≫ kZ Z) ≫ LTheory.sumInl (bB Z) + cJ b ≫ LTheory.sumInr (bB Z)

def v : (Q b).C ⟶ SK Z X := Glue.β (σ (Q b)) X ≫ LTheory.sumInl (bK Z X) + vB b Z ≫ LTheory.sumInr (bK Z X)

abbrev K : ChainComplex V ℤ := LTheory.cone (v Z X)

def pSB : SB Z ⟶ SB Z :=
  LTheory.sumFst (bB Z) ≫ Z.pD ≫ LTheory.sumInl (bB Z) + LTheory.sumSnd (bB Z) ≫ B.p ≫ LTheory.sumInr (bB Z)

def pSK : SK Z X ⟶ SK Z X :=
  LTheory.sumFst (bK Z X) ≫ X.pD ≫ LTheory.sumInl (bK Z X) + LTheory.sumSnd (bK Z X) ≫ pSB Z ≫ LTheory.sumInr (bK Z X)

lemma Qp_fst : (Q b).p ≫ fstQ b = fstQ b ≫ B.p := by simp [LTheory.SymPoincare.sum, fstQ]

lemma vB_comm : (Q b).p ≫ vB b Z = vB b Z ≫ pSB Z := by
  simp (config := {proj := false}) only [vB, pSB, comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
    Qp_cJ_assoc, kZ_pD_assoc]
  rw [← assoc (Q b).p, Qp_fst, assoc, B_p_kZ_assoc]
  simp [cJ, add_comp]

lemma vB_comm_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.SB.{_lu0, _lu1} Z) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) (HSFormal.LTheory.sumInl.{_lu0, _lu1} b))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.vB.{_lu0, _lu1} b Z) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.vB.{_lu0, _lu1} b Z) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.pSB.{_lu0, _lu1} Z) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.vB_comm.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma v_comm : (Q b).p ≫ v Z X = v Z X ≫ pSK Z X := by
  simp (config := {proj := false}) only [v, pSK, comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
    reassoc_of% (Qp_β X), reassoc_of% (β_pD X)]
  rw [vB_comm_assoc]

abbrev pK : K Z X ⟶ K Z X := LTheory.coneMap (Q b).p (pSK Z X) (v_comm Z X)

@[simp]
lemma biprod_inl_fold_f (n : ℤ) : (biprod.inl : Z.D.X n ⟶ _) ≫ (fold Z).f n = Z.pD.f n :=
  inl_fold_f Z n

@[simp] lemma biprod_inl_fold_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) n) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.inl.{_lu0, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fold.{_lu0, _lu1} Z) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Z) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.biprod_inl_fold_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma biprod_inr_fold_f (n : ℤ) : (biprod.inr : (Zn Z).D.X n ⟶ _) ≫ (fold Z).f n = Z.pD.f n :=
  inr_fold_f Z n

def inrD : Z.D ⟶ PairSum.D Z (Zn Z) := LTheory.sumInr (PairSum.bD Z (Zn Z))

@[simp]
lemma inrD_fold : inrD Z ≫ fold Z = Z.pD := inr_fold Z

def mB : SB Z ⟶ PairSum.D Z (Zn Z) :=
  LTheory.sumFst (bB Z) ≫ Z.pD ≫ (LTheory.sumInl (PairSum.bD Z (Zn Z)) - inrD Z) + LTheory.sumSnd (bB Z) ≫ kZ Z ≫ inrD Z

def nka : SK Z X ⟶ Glue.S X (uturn b Z) :=
  LTheory.sumFst (bK Z X) ≫ X.pD ≫ LTheory.sumInl (Glue.bS X (uturn b Z)) +
    LTheory.sumSnd (bK Z X) ≫ mB Z ≫ LTheory.sumInr (Glue.bS X (uturn b Z))

def nkb : SK Z X ⟶ Glue.S X (cyl b) :=
  -(LTheory.sumFst (bK Z X) ≫ X.pD ≫ LTheory.sumInl (Glue.bS X (cyl b)) +
    LTheory.sumSnd (bK Z X) ≫ LTheory.sumSnd (bB Z) ≫ B.p ≫ LTheory.sumInr (Glue.bS X (cyl b)))

lemma Qp_uj : (Q b).p ≫ (uturn b Z).j = (uturn b Z).j := (uturn b Z).p_comp_j

lemma cJ_Bp : cJ b ≫ B.p = cJ b := by simp [cJ, add_comp]

lemma cJ_Bp_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.cJ.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UTurn.cJ.{_lu0, _lu1} b) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.cJ_Bp.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma vB_mB : vB b Z ≫ mB Z = (uturn b Z).j := by
  have h : B.p ≫ Z.j = Z.j := Z.p_comp_j
  simp [vB, mB, uturn, PairSum.j, inrD, cJ, fstQ, comp_add, add_comp, comp_sub, kZ,
    reassoc_of% h]
  abel

lemma hka : (Q b).p ≫ Glue.u (σ (Q b)) X (uturn b Z) = v Z X ≫ nka Z X := by
  simp (config := {proj := false}) only [Glue.u, v, nka, comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
    reassoc_of% (Qp_β X), reassoc_of% (β_pD X), Glue.jY]
  rw [← assoc (Q b).p, Qp_uj, ← assoc (vB b Z), vB_mB]

lemma hkb : (-(Q b).p) ≫ Glue.u (σ (Q b)) X (cyl b) = v Z X ≫ nkb Z X := by
  simp (config := {proj := false}) only [Glue.u, v, nkb, comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
    reassoc_of% (β_pD X), Glue.jY, neg_comp, comp_neg, cyl_j]
  rw [← assoc (Q b).p, Qp_β, ← assoc (Q b).p, Qp_cJ]
  simp [vB, add_comp, cJ_Bp_assoc]
  abel

def ka : K Z X ⟶ Glue.U (σ (Q b)) X (uturn b Z) := LTheory.coneMap (Q b).p (nka Z X) (hka Z X)

def kb : K Z X ⟶ Glue.U (σ (Q b)) X (cyl b) := LTheory.coneMap (-(Q b).p) (nkb Z X) (hkb Z X)

def kK : K Z X ⟶ (bd Z X).C := ka Z X ≫ LTheory.sumInl (bb Z X) + kb Z X ≫ LTheory.sumInr (bb Z X)

abbrev ua := Glue.u (σ (Q b)) X (uturn b Z)

abbrev ub := Glue.u (σ (Q b)) X (cyl b)

def ta (n : ℤ) : (Glue.U (σ (Q b)) X (uturn b Z)).X n ⟶ (K Z X).X n :=
  -(sndX (ua Z X) n ≫ (LTheory.sumSnd (Glue.bS X (uturn b Z))).f n ≫ (sndD Z).f n ≫ Z.pD.f n ≫
    (LTheory.sumInl (bB Z)).f n ≫ (LTheory.sumInr (bK Z X)).f n ≫ inrX (v Z X) n)

def tb (n : ℤ) : (Glue.U (σ (Q b)) X (cyl b)).X n ⟶ (K Z X).X n :=
  -(fstX (ub X) n (n - 1) (down_rel_pred n) ≫ (Q b).p.f (n - 1) ≫
      inlX (v Z X) (n - 1) n (down_rel_pred n)) -
    sndX (ub X) n ≫ (LTheory.sumFst (Glue.bS X (cyl b))).f n ≫ X.pD.f n ≫ (LTheory.sumInl (bK Z X)).f n ≫
      inrX (v Z X) n -
    sndX (ub X) n ≫ (LTheory.sumSnd (Glue.bS X (cyl b))).f n ≫ B.p.f n ≫
      ((kZ Z).f n ≫ (LTheory.sumInl (bB Z)).f n + (LTheory.sumInr (bB Z)).f n) ≫ (LTheory.sumInr (bK Z X)).f n ≫
        inrX (v Z X) n

def tS (n : ℤ) : (bd Z X).C.X n ⟶ (K Z X).X n :=
  (LTheory.sumFst (bb Z X)).f n ≫ ta Z X n + (LTheory.sumSnd (bb Z X)).f n ≫ tb Z X n

def sW (n : ℤ) : (W' Z X).X n ⟶ (Glue.U (σ (Q b)) X (uturn b Z)).X n :=
  fstX (w Z X) n (n - 1) (down_rel_pred n) ≫ (Q b).p.f (n - 1) ≫
      inlX (ua Z X) (n - 1) n (down_rel_pred n) +
    sndX (w Z X) n ≫ (LTheory.sumFst (bW Z X)).f n ≫ X.pD.f n ≫
      (LTheory.sumInl (Glue.bS X (uturn b Z))).f n ≫ inrX (ua Z X) n +
    sndX (w Z X) n ≫ (LTheory.sumSnd (bW Z X)).f n ≫ Z.pD.f n ≫ (LTheory.sumInl (PairSum.bD Z (Zn Z))).f n ≫
      (LTheory.sumInr (Glue.bS X (uturn b Z))).f n ≫ inrX (ua Z X) n

def sS (n : ℤ) : (W' Z X).X n ⟶ (bd Z X).C.X n := sW Z X n ≫ (LTheory.sumInl (bb Z X)).f n

lemma sq (n : ℤ) : sS Z X n ≫ (jj Z X).f n = (pW Z X).f n := by
  have e : (LTheory.sumInl (bb Z X)).f n ≫ (jj Z X).f n = (fa Z X).f n := by rw [← comp_f, inl_jj]
  rw [sS, assoc, e]
  apply ext_from_X (w Z X) (n - 1) n (down_rel_pred n)
  · simp [sW, fa]
  · simp only [sW, fa, comp_add, inrX_sndX_assoc, inrX_fstX_assoc, zero_comp, zero_add, assoc,
      inrX_coneMap_f, inrX_coneMap_f_assoc]
    apply biprod.hom_ext' <;> simp [na, pSW, fold, PairSum.bD, sndD, add_comp, comp_add]

@[simp]
lemma Qp_f_idem (n : ℤ) : (Q b).p.f n ≫ (Q b).p.f n = (Q b).p.f n := by
  rw [← comp_f, (Q b).p_idem]

lemma it (n : ℤ) : (kK Z X).f n ≫ tS Z X n = (pK Z X).f n := by
  simp only [kK, tS, add_f_apply, comp_f, add_comp, comp_add, assoc, sumInl_f_sumFst_f_assoc,
    sumInl_f_sumSnd_f_assoc, sumInr_f_sumFst_f_assoc, sumInr_f_sumSnd_f_assoc, zero_comp,
    comp_zero, add_zero, zero_add]
  apply ext_from_X (v Z X) (n - 1) n (down_rel_pred n)
  · simp [ka, kb, ta, tb]
    abel
  · simp only [ka, kb, ta, tb, comp_add, inrX_coneMap_f_assoc, assoc, comp_neg, comp_sub,
      inrX_coneMap_f]
    apply biprod.hom_ext'
    · simp [nka, nkb, pSK]
    · apply biprod.hom_ext' <;> simp [nka, nkb, pSK, pSB, mB, inrD, sndD]

@[simp]
lemma inl_bd_p_f (n : ℤ) : (LTheory.sumInl (bb Z X)).f n ≫ (bd Z X).p.f n =
    (Glue.pU (σ (Q b)) X (uturn b Z)).f n ≫ (LTheory.sumInl (bb Z X)).f n := by
  simp [LTheory.SymPoincare.sum, add_comp, comp_add, union_p]

@[simp] lemma inl_bd_p_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X n)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Ua.{_lu0, _lu1} Z X)) (HSFormal.LTheory.sumInl.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Ub.{_lu0, _lu1} X)) (HSFormal.LTheory.sumInr.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X))))) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.pU.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) n) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.inl_bd_p_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inr_bd_p_f (n : ℤ) : (LTheory.sumInr (bb Z X)).f n ≫ (bd Z X).p.f n =
    (Glue.pU (σ (Q b)) X (cyl b)).f n ≫ (LTheory.sumInr (bb Z X)).f n := by
  simp [LTheory.SymPoincare.sum, LTheory.SymPoincare.neg, add_comp, comp_add, union_p]

@[simp] lemma inr_bd_p_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X n)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Ua.{_lu0, _lu1} Z X)) (HSFormal.LTheory.sumInl.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Ub.{_lu0, _lu1} X)) (HSFormal.LTheory.sumInr.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X))))) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.pU.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.cyl.{_lu0, _lu1} b)) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) n) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.inr_bd_p_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma uturn_pD_sndD_f (n : ℤ) : (uturn b Z).pD.f n ≫ (sndD Z).f n = (sndD Z).f n ≫ Z.pD.f n := by
  simp [uturn, sndD, PairSum.pD, add_comp]

@[simp] lemma uturn_pD_sndD_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) n) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.sndD.{_lu0, _lu1} Z) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.sndD.{_lu0, _lu1} Z) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Z) n) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.uturn_pD_sndD_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inlD_uturn_pD_f (n : ℤ) : (LTheory.sumInl (PairSum.bD Z (Zn Z))).f n ≫ (uturn b Z).pD.f n =
    Z.pD.f n ≫ (LTheory.sumInl (PairSum.bD Z (Zn Z))).f n := by
  simp [uturn, PairSum.pD, comp_add]

@[simp]
lemma biprod_inl_uturn_pD_f (n : ℤ) : (biprod.inl : Z.D.X n ⟶ _) ≫ (uturn b Z).pD.f n =
    Z.pD.f n ≫ biprod.inl :=
  inlD_uturn_pD_f Z n

@[simp] lemma biprod_inl_uturn_pD_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) n) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.inl.{_lu0, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Z) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.inl.{_lu0, _lu1} h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.biprod_inl_uturn_pD_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma biprod_inr_uturn_pD_f (n : ℤ) : (biprod.inr : (Zn Z).D.X n ⟶ _) ≫ (uturn b Z).pD.f n =
    Z.pD.f n ≫ biprod.inr := by
  simp [uturn, PairSum.pD, comp_add]

@[simp] lemma biprod_inr_uturn_pD_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) n) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.inr.{_lu0, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} Z) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.inr.{_lu0, _lu1} h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.biprod_inr_uturn_pD_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ta_kar (n : ℤ) : (Glue.pU (σ (Q b)) X (uturn b Z)).f n ≫ ta Z X n ≫ (pK Z X).f n =
    ta Z X n := by
  simp [ta, Glue.pS, pSK, pSB, PairSum.pD, sndD, add_comp, comp_add]

lemma tb_kar (n : ℤ) : (Glue.pU (σ (Q b)) X (cyl b)).f n ≫ tb Z X n ≫ (pK Z X).f n =
    tb Z X n := by
  simp [tb, Glue.pS, pSK, pSB, cyl_pD, add_comp, comp_add]

lemma t_kar (n : ℤ) : (bd Z X).p.f n ≫ tS Z X n ≫ (pK Z X).f n = tS Z X n := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · change (LTheory.sumInl (bb Z X)).f n ≫ _ = (LTheory.sumInl (bb Z X)).f n ≫ _
    rw [inl_bd_p_f_assoc]
    simp only [tS, comp_add, sumInl_f_sumFst_f_assoc, sumInl_f_sumSnd_f_assoc,
      zero_comp, add_zero, add_comp, assoc, comp_zero]
    exact ta_kar Z X n
  · change (LTheory.sumInr (bb Z X)).f n ≫ _ = (LTheory.sumInr (bb Z X)).f n ≫ _
    rw [inr_bd_p_f_assoc]
    simp only [tS, comp_add, sumInr_f_sumFst_f_assoc, sumInr_f_sumSnd_f_assoc,
      zero_comp, zero_add, add_comp, assoc, comp_zero]
    exact tb_kar Z X n

lemma sW_kar (n : ℤ) : (pW Z X).f n ≫ sW Z X n ≫ (Glue.pU (σ (Q b)) X (uturn b Z)).f n =
    sW Z X n := by
  simp [sW, pSW, Glue.pS, PairSum.pD, add_comp, comp_add]

lemma s_kar (n : ℤ) : (pW Z X).f n ≫ sS Z X n ≫ (bd Z X).p.f n = sS Z X n := by
  simp (config := {proj := false}) only [sS, assoc, inl_bd_p_f]
  rw [← assoc, ← assoc, assoc _ (sW Z X n), sW_kar]

lemma totA (n : ℤ) : ta Z X n ≫ (ka Z X).f n + (fa Z X).f n ≫ sW Z X n =
    (Glue.pU (σ (Q b)) X (uturn b Z)).f n := by
  apply ext_from_X (ua Z X) (n - 1) n (down_rel_pred n)
  · simp [ta, ka, fa, sW]
  · simp only [ta, ka, fa, sW, comp_add, inrX_coneMap_f_assoc, assoc, comp_neg, add_comp,
      inrX_coneMap_f, neg_comp, inrX_sndX_assoc, inrX_fstX_assoc, zero_comp, zero_add]
    apply biprod.hom_ext'
    · simp [nka, na, Glue.pS]
    · apply biprod.hom_ext' <;> simp [nka, na, Glue.pS, mB, inrD, sndD, fold, PairSum.pD, add_comp, comp_add]

lemma totB (n : ℤ) : ta Z X n ≫ (kb Z X).f n = 0 := by
  simp [ta, kb, nkb]

lemma totC (n : ℤ) : tb Z X n ≫ (ka Z X).f n + (fb Z X).f n ≫ sW Z X n = 0 := by
  apply ext_from_X (ub X) (n - 1) n (down_rel_pred n)
  · simp [tb, ka, fb, sW]
  · simp only [tb, ka, fb, sW, comp_add, inrX_coneMap_f_assoc, assoc, comp_neg, add_comp,
      inrX_coneMap_f, neg_comp, inrX_sndX_assoc, inrX_fstX_assoc, zero_comp, zero_add, comp_sub,
      sub_comp]
    apply biprod.hom_ext' <;> simp [nka, nb, Glue.pS, mB, inrD, sndD]

lemma totD (n : ℤ) : tb Z X n ≫ (kb Z X).f n = (Glue.pU (σ (Q b)) X (cyl b)).f n := by
  apply ext_from_X (ub X) (n - 1) n (down_rel_pred n)
  · simp [tb, kb]
    abel
  · simp only [tb, kb, comp_add, inrX_coneMap_f_assoc, assoc, comp_neg, add_comp,
      inrX_coneMap_f, neg_comp, inrX_sndX_assoc, inrX_fstX_assoc, zero_comp, zero_add, comp_sub,
      sub_comp]
    apply biprod.hom_ext' <;> simp [nkb, Glue.pS, cyl_pD]

@[simp]
lemma inl_jj_f (n : ℤ) : (LTheory.sumInl (bb Z X)).f n ≫ (jj Z X).f n = (fa Z X).f n := by
  rw [← comp_f, inl_jj]

@[simp] lemma inl_jj_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.W'.{_lu0, _lu1} Z X) n) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.jj.{_lu0, _lu1} Z X) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fa.{_lu0, _lu1} Z X) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.inl_jj_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inr_jj_f (n : ℤ) : (LTheory.sumInr (bb Z X)).f n ≫ (jj Z X).f n = (fb Z X).f n := by
  rw [← comp_f, inr_jj]

@[simp] lemma inr_jj_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.W'.{_lu0, _lu1} Z X) n) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bb.{_lu0, _lu1} Z X)) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.jj.{_lu0, _lu1} Z X) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fb.{_lu0, _lu1} Z X) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.inr_jj_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma total (n : ℤ) : tS Z X n ≫ (kK Z X).f n + (jj Z X).f n ≫ sS Z X n = (bd Z X).p.f n := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · change (LTheory.sumInl (bb Z X)).f n ≫ _ = (LTheory.sumInl (bb Z X)).f n ≫ _
    have e : (LTheory.sumInl (bb Z X)).f n ≫ (tS Z X n ≫ (kK Z X).f n + (jj Z X).f n ≫ sS Z X n) =
        (ta Z X n ≫ (ka Z X).f n + (fa Z X).f n ≫ sW Z X n) ≫ (LTheory.sumInl (bb Z X)).f n +
          (ta Z X n ≫ (kb Z X).f n) ≫ (LTheory.sumInr (bb Z X)).f n := by
      simp only [tS, sS, kK, comp_add, add_comp, assoc, sumInl_f_sumFst_f_assoc,
        sumInl_f_sumSnd_f_assoc, zero_comp, add_zero, add_f_apply, comp_f, inl_jj_f_assoc]
      abel
    rw [e, totA, totB, zero_comp, add_zero, inl_bd_p_f]
  · change (LTheory.sumInr (bb Z X)).f n ≫ _ = (LTheory.sumInr (bb Z X)).f n ≫ _
    have e : (LTheory.sumInr (bb Z X)).f n ≫ (tS Z X n ≫ (kK Z X).f n + (jj Z X).f n ≫ sS Z X n) =
        (tb Z X n ≫ (ka Z X).f n + (fb Z X).f n ≫ sW Z X n) ≫ (LTheory.sumInl (bb Z X)).f n +
          (tb Z X n ≫ (kb Z X).f n) ≫ (LTheory.sumInr (bb Z X)).f n := by
      simp only [tS, sS, kK, comp_add, add_comp, assoc, sumInr_f_sumFst_f_assoc,
        sumInr_f_sumSnd_f_assoc, zero_comp, zero_add, add_f_apply, comp_f, inr_jj_f_assoc]
      abel
    rw [e, totC, totD, zero_comp, zero_add, inr_bd_p_f]

def split : LTheory.KarSplit (pK Z X) (bd Z X).p (pW Z X) (kK Z X) (jj Z X) where
  t := tS Z X
  s := sS Z X
  t_kar := t_kar Z X
  s_kar := s_kar Z X
  it := it Z X
  sq := sq Z X
  total := total Z X

end UTurn

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRelLadder
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V] [Linear ℚ V]

section StarBiprod

variable {A A' : V}

@[simp]
lemma star_biprod_fst_inl : J.star (biprod.fst : A ⊞ A' ⟶ A) ≫ J.star biprod.inl = 𝟙 _ := by
  rw [← J.star_comp, biprod.inl_fst, J.star_id]

@[simp] lemma star_biprod_fst_inl_assoc {Z : V} (h : A ⟶ Z) :
    J.star (biprod.fst : A ⊞ A' ⟶ A) ≫ J.star biprod.inl ≫ h = h := by
  rw [← Category.assoc, star_biprod_fst_inl, Category.id_comp]
@[simp]
lemma star_biprod_fst_inr : J.star (biprod.fst : A ⊞ A' ⟶ A) ≫ J.star biprod.inr = 0 := by
  rw [← J.star_comp, biprod.inr_fst, J.star_zero]

@[simp] lemma star_biprod_fst_inr_assoc {Z : V} (h : A' ⟶ Z) :
    J.star (biprod.fst : A ⊞ A' ⟶ A) ≫ J.star biprod.inr ≫ h = 0 ≫ h := by
  rw [← Category.assoc, star_biprod_fst_inr]
@[simp]
lemma star_biprod_snd_inl : J.star (biprod.snd : A ⊞ A' ⟶ A') ≫ J.star biprod.inl = 0 := by
  rw [← J.star_comp, biprod.inl_snd, J.star_zero]

@[simp] lemma star_biprod_snd_inl_assoc {Z : V} (h : A ⟶ Z) :
    J.star (biprod.snd : A ⊞ A' ⟶ A') ≫ J.star biprod.inl ≫ h = 0 ≫ h := by
  rw [← Category.assoc, star_biprod_snd_inl]
@[simp]
lemma star_biprod_snd_inr : J.star (biprod.snd : A ⊞ A' ⟶ A') ≫ J.star biprod.inr = 𝟙 _ := by
  rw [← J.star_comp, biprod.inr_snd, J.star_id]

@[simp] lemma star_biprod_snd_inr_assoc {Z : V} (h : A' ⟶ Z) :
    J.star (biprod.snd : A ⊞ A' ⟶ A') ≫ J.star biprod.inr ≫ h = h := by
  rw [← Category.assoc, star_biprod_snd_inr, Category.id_comp]
lemma star_comp_star {A₁ A₂ A₃ : V} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) :
    J.star g ≫ J.star f = J.star (f ≫ g) := (J.star_comp f g).symm

lemma star_comp_star_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {A₁ A₂ A₃ : V} (f : Quiver.Hom.{_lu0, _lu1} A₁ A₂) (g : Quiver.Hom.{_lu0, _lu1} A₂ A₃) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} A₁ Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J g) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J f) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} f g)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_comp_star.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma biprod_ext_star {T : V} {f g : A ⊞ A' ⟶ T}
    (h₁ : J.star biprod.fst ≫ f = J.star biprod.fst ≫ g)
    (h₂ : J.star biprod.snd ≫ f = J.star biprod.snd ≫ g) : f = g := by
  have e (x : A ⊞ A' ⟶ T) : x = J.star biprod.inl ≫ J.star biprod.fst ≫ x +
      J.star biprod.inr ≫ J.star biprod.snd ≫ x := by
    rw [← assoc, ← assoc, ← J.star_comp, ← J.star_comp, ← add_comp, ← J.star_add,
      biprod.total, J.star_id, id_comp]
  rw [e f, e g, h₁, h₂]

end StarBiprod

namespace UTurn

open Union

variable {B : LTheory.SymPoincare J N} {b : ∀ r, BinaryBicone (B.C.X r) (B.C.X r)} (Z : LTheory.PairOn B.neg)
  (X : LTheory.PairOn (Q b))

variable (b) in

abbrev Bc : ChainComplex V ℤ := LTheory.cone (vB b Z)

variable (b) in

abbrev pBc : Bc b Z ⟶ Bc b Z := LTheory.coneMap (Q b).p (pSB Z) (vB_comm Z)

def iK : X.D ⟶ K Z X := X.pD ≫ LTheory.sumInl (bK Z X) ≫ inr (v Z X)

lemma v_sumSnd : v Z X ≫ LTheory.sumSnd (bK Z X) = vB b Z := by simp [v, add_comp]

lemma qK_comm : (Q b).p ≫ vB b Z = v Z X ≫ LTheory.sumSnd (bK Z X) ≫ pSB Z := by
  rw [← assoc, v_sumSnd, vB_comm]

def qK : K Z X ⟶ Bc b Z := LTheory.coneMap (Q b).p (LTheory.sumSnd (bK Z X) ≫ pSB Z) (qK_comm Z X)

def tK (n : ℤ) : (K Z X).X n ⟶ X.D.X n :=
  sndX (v Z X) n ≫ (LTheory.sumFst (bK Z X)).f n ≫ X.pD.f n

def sK (n : ℤ) : (Bc b Z).X n ⟶ (K Z X).X n :=
  fstX (vB b Z) n (n - 1) (down_rel_pred n) ≫ (Q b).p.f (n - 1) ≫
      inlX (v Z X) (n - 1) n (down_rel_pred n) +
    sndX (vB b Z) n ≫ (pSB Z).f n ≫ (LTheory.sumInr (bK Z X)).f n ≫ inrX (v Z X) n

@[simp]
lemma pSB_idem_f (n : ℤ) : (pSB Z).f n ≫ (pSB Z).f n = (pSB Z).f n := by
  apply biprod.hom_ext' <;> simp [pSB]

@[simp] lemma pSB_idem_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bB.{_lu0, _lu1} Z n)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.pSB.{_lu0, _lu1} Z) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.pSB.{_lu0, _lu1} Z) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.pSB.{_lu0, _lu1} Z) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.pSB_idem_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
def splitK : LTheory.KarSplit X.pD (pK Z X) (pBc b Z) (iK Z X) (qK Z X) where
  t := tK Z X
  s := sK Z X
  t_kar n := by simp [tK, pSK]
  s_kar n := by
    apply ext_from_X (vB b Z) (n - 1) n (down_rel_pred n)
    · simp [sK]
    · simp [sK, pSK]
  it n := by simp [iK, tK]
  sq n := by
    apply ext_from_X (vB b Z) (n - 1) n (down_rel_pred n)
    · simp [sK, qK]
    · simp [sK, qK]
  total n := by
    apply ext_from_X (v Z X) (n - 1) n (down_rel_pred n)
    · simp [tK, iK, qK, sK]
    · simp only [tK, iK, qK, sK, comp_f, comp_add, add_comp, assoc, inrX_sndX_assoc,
        inrX_coneMap_f_assoc, inrX_coneMap_f, inrX_fstX_assoc, zero_comp, zero_add]
      apply biprod.hom_ext' <;> simp [pSK]

abbrev pcX : LTheory.cone X.j ⟶ LTheory.cone X.j :=
  LTheory.coneMap (Q b).p X.pD (comm_of_kar (Q b).p_idem X.pD_idem X.j_kar)

def ιZk : Z.D ⟶ W' Z X := Z.pD ≫ ιZ Z X

lemma πW_comm : (Q b).p ≫ X.j = w Z X ≫ LTheory.sumFst (bW Z X) ≫ X.pD := by
  have h : (Q b).p ≫ X.j = X.j := X.p_comp_j
  simp [w, add_comp, β_eq, h, X.j_comp_pD]

def πW : W' Z X ⟶ LTheory.cone X.j := LTheory.coneMap (Q b).p (LTheory.sumFst (bW Z X) ≫ X.pD) (πW_comm Z X)

def tW (n : ℤ) : (W' Z X).X n ⟶ Z.D.X n := sndX (w Z X) n ≫ (LTheory.sumSnd (bW Z X)).f n ≫ Z.pD.f n

def sWc (n : ℤ) : (LTheory.cone X.j).X n ⟶ (W' Z X).X n :=
  fstX X.j n (n - 1) (down_rel_pred n) ≫ (Q b).p.f (n - 1) ≫
      inlX (w Z X) (n - 1) n (down_rel_pred n) +
    sndX X.j n ≫ X.pD.f n ≫ (LTheory.sumInl (bW Z X)).f n ≫ inrX (w Z X) n

def splitW : LTheory.KarSplit Z.pD (pW Z X) (pcX X) (ιZk Z X) (πW Z X) where
  t := tW Z X
  s := sWc Z X
  t_kar n := by simp [tW, pSW]
  s_kar n := by
    apply ext_from_X X.j (n - 1) n (down_rel_pred n)
    · simp [sWc]
    · simp [sWc, pSW]
  it n := by simp [ιZk, tW]
  sq n := by
    apply ext_from_X X.j (n - 1) n (down_rel_pred n)
    · simp [sWc, πW]
    · simp [sWc, πW]
  total n := by
    apply ext_from_X (w Z X) (n - 1) n (down_rel_pred n)
    · simp [tW, ιZk, πW, sWc]
    · simp only [tW, ιZk, πW, sWc, comp_f, comp_add, add_comp, assoc, inrX_sndX_assoc,
        inrX_coneMap_f_assoc, inrX_coneMap_f, inrX_fstX_assoc, zero_comp, zero_add]
      apply biprod.hom_ext' <;> simp [pSW]

variable (b) in

def c₀ : B.C ⟶ (Q b).C := (LTheory.sumInl b - LTheory.sumInr b) ≫ (Q b).p

def c₁ : Z.D ⟶ SB Z := Z.pD ≫ LTheory.sumInl (bB Z)

lemma c_comm : c₀ b ≫ vB b Z = Z.j ≫ c₁ Z := by
  have h : B.p ≫ Z.j = Z.j := Z.p_comp_j
  rw [c₀, assoc, vB_comm, ← assoc]
  simp [vB, fstQ, cJ, kZ, pSB, c₁, add_comp, comp_add, sub_comp, comp_sub, Z.j_comp_pD,
    reassoc_of% h]

def c : LTheory.cone Z.j ⟶ Bc b Z := LTheory.coneMap (c₀ b) (c₁ Z) (c_comm Z)

variable (b) in

def c'₀ : (Q b).C ⟶ B.C := -(LTheory.sumSnd b ≫ B.p)

def c'₁ : SB Z ⟶ Z.D := LTheory.sumFst (bB Z) ≫ Z.pD - LTheory.sumSnd (bB Z) ≫ kZ Z

lemma c'_comm : c'₀ b ≫ Z.j = vB b Z ≫ c'₁ Z := by
  have h : B.p ≫ Z.j = Z.j := Z.p_comp_j
  simp [vB, fstQ, cJ, kZ, c'₀, c'₁, add_comp, comp_add, sub_comp, comp_sub, Z.j_comp_pD,
    reassoc_of% h, h]

def c' : Bc b Z ⟶ LTheory.cone Z.j := LTheory.coneMap (c'₀ b) (c'₁ Z) (c'_comm Z)

abbrev pcZ : LTheory.cone Z.j ⟶ LTheory.cone Z.j :=
  LTheory.coneMap B.neg.p Z.pD (comm_of_kar B.neg.p_idem Z.pD_idem Z.j_kar)

lemma c_c' : c Z (b := b) ≫ c' Z = pcZ Z := by
  rw [c, c', coneMap_comp]
  apply coneMap_ext'
  · simp [c₀, c'₀, LTheory.SymPoincare.sum, LTheory.SymPoincare.neg, sub_comp, add_comp, comp_add]
  · simp [c₁, c'₁, comp_sub]

lemma c'_kar : pBc b Z ≫ c' Z ≫ pcZ Z = c' Z := by
  rw [c', coneMap_comp, coneMap_comp]
  apply coneMap_ext'
  · simp [c'₀, LTheory.SymPoincare.sum, LTheory.SymPoincare.neg, add_comp, comp_add]
  · ext n : 1
    apply biprod.hom_ext' <;> simp [c'₁, pSB, comp_sub, sub_comp]

@[simp]
lemma vB_f_fst (m : ℤ) : (vB b Z).f m ≫ (biprod.fst : (SB Z).X m ⟶ _) =
    (LTheory.sumFst b).f m ≫ (kZ Z).f m := by
  simp [vB, fstQ, add_comp]

@[simp]
lemma vB_f_snd (m : ℤ) : (vB b Z).f m ≫ (biprod.snd : (SB Z).X m ⟶ _) =
    (LTheory.sumFst b).f m ≫ B.p.f m + (LTheory.sumSnd b).f m ≫ B.p.f m := by
  simp [vB, cJ, add_comp]

@[simp] lemma vB_f_snd_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.vB.{_lu0, _lu1} b Z) m) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.snd.{_lu0, _lu1} h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) m) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) m) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) m))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.vB_f_snd.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inl_vB_f (m : ℤ) : (b m).inl ≫ (vB b Z).f m =
    (kZ Z).f m ≫ (biprod.inl : _ ⟶ (SB Z).X m) + B.p.f m ≫ biprod.inr := by
  simp [vB, fstQ, cJ, add_comp, comp_add]

@[simp] lemma inl_vB_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.UTurn.bB.{_lu0, _lu1} Z m)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} (b m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.vB.{_lu0, _lu1} b Z) m) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.kZ.{_lu0, _lu1} Z) m) CategoryTheory.Limits.biprod.inl.{_lu0, _lu1}) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) m) CategoryTheory.Limits.biprod.inr.{_lu0, _lu1})) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.inl_vB_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable (b) in

def hB (a a' : ℤ) (h : (ComplexShape.down ℤ).Rel a' a) : (Bc b Z).X a ⟶ (Bc b Z).X a' :=
  sndX (vB b Z) a ≫ (LTheory.sumSnd (bB Z)).f a ≫ B.p.f a ≫ (LTheory.sumInl b).f a ≫ inlX (vB b Z) a a' h

lemma c'_c_add (n : ℤ) : (c' Z ≫ c Z).f n + (Homotopy.nullHomotopicMap' (hB b Z)).f n =
    (pBc b Z).f n := by
  rw [Homotopy.nullHomotopicMap'_f (down_rel_succ n) (down_rel_pred n)]
  apply ext_from_X (vB b Z) (n - 1) n (down_rel_pred n)
  · simp [c, c', hB, homotopyCofiber_d,
      inlX_d_assoc (vB b Z) n (n - 1) (n - 1 - 1) (down_rel_pred n) (down_rel_pred (n - 1)),
      c₀, c'₀, LTheory.SymPoincare.sum, add_comp, comp_add, sub_comp, comp_sub]
    abel
  · simp [c, c', hB, homotopyCofiber_d,
      inlX_d (vB b Z) (n + 1) n (n - 1) (down_rel_succ n) (down_rel_pred n),
      c₁, c'₁, pSB, add_comp, comp_add, sub_comp, comp_sub]
    abel

def c'cHomotopy : Homotopy (c' Z ≫ c Z) (pBc b Z) :=
  (LTheory.homotopyCongr ((Homotopy.refl (c' Z ≫ c Z)).add (Homotopy.nullHomotopy' (hB b Z)))
    (by ext n; exact c'_c_add Z n) (add_zero _)).symm

lemma isKarEquiv_c : LTheory.IsKarEquiv (pcZ Z) (pBc b Z) (c Z) :=
  ⟨c' Z, c'_kar Z, ⟨c'cHomotopy Z⟩, ⟨Homotopy.ofEq (c_c' Z)⟩⟩

lemma pSK_idem : pSK Z X ≫ pSK Z X = pSK Z X := by
  ext n : 1
  apply biprod.hom_ext'
  · simp [pSK]
  · apply biprod.hom_ext' <;> simp [pSK, pSB]

lemma pK_idem : pK Z X ≫ pK Z X = pK Z X := coneMap_idem _ (Q b).p_idem (pSK_idem Z X)

def lamT : Compression.dualComplex J (N + 1) (K Z X) ⟶ W' Z X :=
  (split Z X).lam (pK_idem Z X) (bd Z X).p_idem (phiD Z X) (jj_phiD_jj Z X)

lemma lamT_f (r : ℤ) : (lamT Z X).f r =
    J.star (tS Z X (N + 1 - r)) ≫ (phiD Z X).f r ≫ (jj Z X).f r := rfl

lemma tS_qK_fstX (n k : ℤ) (h : (ComplexShape.down ℤ).Rel n k) :
    tS Z X n ≫ (qK Z X).f n ≫ fstX (vB b Z) n k h =
      -((LTheory.sumSnd (bb Z X)).f n ≫ fstX (ub X) n k h ≫ (Q b).p.f k) := by
  obtain rfl : k = n - 1 := by simp at h; omega
  simp [tS, ta, tb, qK]
  abel

lemma tS_qK_sndX_fst (n : ℤ) :
    tS Z X n ≫ (qK Z X).f n ≫ sndX (vB b Z) n ≫ (biprod.fst : (SB Z).X n ⟶ _) =
      -((LTheory.sumFst (bb Z X)).f n ≫ sndX (ua Z X) n ≫ (LTheory.sumSnd (Glue.bS X (uturn b Z))).f n ≫
        (sndD Z).f n ≫ Z.pD.f n) -
      (LTheory.sumSnd (bb Z X)).f n ≫ sndX (ub X) n ≫ (LTheory.sumSnd (Glue.bS X (cyl b))).f n ≫ B.p.f n ≫
        (kZ Z).f n := by
  simp [tS, ta, tb, qK, pSB, comp_add, add_comp]
  abel

lemma tS_qK_sndX_snd (n : ℤ) :
    tS Z X n ≫ (qK Z X).f n ≫ sndX (vB b Z) n ≫ (biprod.snd : (SB Z).X n ⟶ _) =
      -((LTheory.sumSnd (bb Z X)).f n ≫ sndX (ub X) n ≫ (LTheory.sumSnd (Glue.bS X (cyl b))).f n ≫ B.p.f n) := by
  simp [tS, ta, tb, qK, pSB, comp_add, add_comp]

lemma star_fst_phiD_jj (r : ℤ) :
    J.star ((LTheory.sumFst (bb Z X)).f (N + 1 - r)) ≫ (phiD Z X).f r ≫ (jj Z X).f r =
      (phiT X (uturn b Z)).f r ≫ (fa Z X).f r := by
  simp only [phiD, sub_f_apply, comp_f, dualHom_f, sub_comp, comp_sub, assoc, inl_jj_f, inr_jj_f,
    star_sumFst_sumInl_assoc, star_sumFst_sumInr_assoc, zero_comp, sub_zero, id_comp]

lemma star_snd_phiD_jj (r : ℤ) :
    J.star ((LTheory.sumSnd (bb Z X)).f (N + 1 - r)) ≫ (phiD Z X).f r ≫ (jj Z X).f r =
      -((phiT X (cyl b)).f r ≫ (fb Z X).f r) := by
  simp only [phiD, sub_f_apply, comp_f, dualHom_f, sub_comp, comp_sub, assoc, inl_jj_f, inr_jj_f,
    star_sumSnd_sumInl_assoc, star_sumSnd_sumInr_assoc, zero_comp, zero_sub, id_comp]
  abel

lemma star_sndD_relTop_fold (r : ℤ) :
    J.star ((sndD Z).f (N + 1 - r)) ≫ LTheory.relTop (uturn b Z).δφ r ≫ (fold Z).f r =
      -LTheory.relTop Z.δφ r := by
  simp only [LTheory.relTop, assoc]
  erw [star_f_XIsoOfEq_assoc (sndD Z) (by omega : N + 1 - r = N - (r - 1))]
  simp [uturn, PairSum.δφ_hom, sndD, fold, PairSum.bD, add_comp, comp_add, Double.Xn_δφ_hom, Double.δφ_pD]

lemma star_sndD_relTop_fold_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (r : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) r) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.sndD.{_lu0, _lu1} Z) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairOn.δφ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} b Z)) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.fold.{_lu0, _lu1} Z) r) h))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Neg.neg.{_lu0} (HSFormal.LTheory.relTop.{_lu0, _lu1} (HSFormal.LTheory.PairOn.δφ.{_lu0, _lu1} Z) r)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_sndD_relTop_fold.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_phiT_fa (r : ℤ) :
    J.star ((LTheory.sumSnd (Glue.bS X (uturn b Z))).f (N + 1 - r)) ≫
      J.star (sndX (ua Z X) (N + 1 - r)) ≫ (phiT X (uturn b Z)).f r ≫ (fa Z X).f r =
        LTheory.relTop (uturn b Z).δφ r ≫ (fold Z).f r ≫ (ιZ Z X).f r := by
  rw [reassoc_of% (star_sndX_phiT X (uturn b Z) r), ιY_f_fa_f]

lemma star_sndX_phiT_cyl (r : ℤ) :
    J.star ((LTheory.sumSnd (Glue.bS X (cyl b))).f (N + 1 - r)) ≫
      J.star (sndX (ub X) (N + 1 - r)) ≫ (phiT X (cyl b)).f r = 0 := by
  rw [star_sndX_phiT X (cyl b) r, LTheory.relTop]
  erw [cyl_δφ_hom]; simp

lemma star_sndX_phiT_cyl_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} {b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) r)} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.U.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} b)) X (HSFormal.LTheory.UTurn.cyl.{_lu0, _lu1} b)) r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} X (HSFormal.LTheory.UTurn.cyl.{_lu0, _lu1} b))) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.UTurn.ub.{_lu0, _lu1} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Union.phiT.{_lu0, _lu1} X (HSFormal.LTheory.UTurn.cyl.{_lu0, _lu1} b)) r) h))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UTurn.star_sndX_phiT_cyl.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_phiT_fb (r : ℤ) :
    J.star (fstX (ub X) (N + 1 - r) (N - r) (down_rel_sub N r)) ≫ (phiT X (cyl b)).f r ≫
      (fb Z X).f r = r.negOnePow • ((Q b).φ.f r ≫ (cJ b).f r ≫ (kZ Z).f r ≫ (ιZ Z X).f r) := by
  rw [reassoc_of% (star_fstX_phiT X (cyl b) r)]
  have h : (Glue.ιY (σ (Q b)) X (cyl b)).f r ≫ (fb Z X).f r = (kZ Z).f r ≫ (ιZ Z X).f r := by
    rw [← comp_f, ιY_fb, comp_f]
  simp [Linear.units_smul_comp, h, cyl_j]

lemma Qφ_cJ (r : ℤ) : (Q b).φ.f r ≫ (cJ b).f r =
    (J.star ((LTheory.sumInl b).f (N - r)) - J.star ((LTheory.sumInr b).f (N - r))) ≫ B.φ.f r := by
  have hφ (m : ℤ) : B.φ.f m ≫ B.p.f m = B.φ.f m := by rw [← comp_f, B.φ_comp_p]
  simp [LTheory.SymPoincare.sum, cJ, add_comp, comp_add, sub_comp, hφ]
  abel

@[simp]
lemma c₁_f_fst (n : ℤ) : (c₁ Z).f n ≫ (biprod.fst : (SB Z).X n ⟶ _) = Z.pD.f n := by simp [c₁]

@[simp]
lemma c₁_f_snd (n : ℤ) : (c₁ Z).f n ≫ (biprod.snd : (SB Z).X n ⟶ _) = 0 := by simp [c₁]

lemma relTop_pD (r : ℤ) : LTheory.relTop Z.δφ r ≫ Z.pD.f r = LTheory.relTop Z.δφ r := by
  simp only [LTheory.relTop, assoc, Double.δφ_pD]

def lL : Compression.dualComplex J (N + 1) (Bc b Z) ⟶ Z.D := Compression.dualHom J (N + 1) (c Z) ≫ LTheory.relDuality Z.δφ

lemma left_square : Compression.dualHom J (N + 1) (qK Z X) ≫ lamT Z X = lL Z ≫ ιZk Z X := by
  ext r
  have hr : (ComplexShape.down ℤ).Rel (N + 1 - r) (N - r) := down_rel_sub N r
  simp only [comp_f, dualHom_f, lamT_f, lL, assoc]
  apply LTheory.cone.ext_star (J := J) (vB b Z) (N + 1 - r) (N - r) hr
  · rw [star_comp_star_assoc, star_comp_star_assoc, tS_qK_fstX Z X _ _ hr,
      star_comp_star_assoc, c, coneMap_f_fstX, J.star_neg, neg_comp, J.star_comp, J.star_comp,
      assoc, assoc, star_snd_phiD_jj, comp_neg, comp_neg, neg_neg, star_fstX_phiT_fb,
      J.star_comp, assoc, relDuality_f]
    simp only [add_comp, comp_add, assoc, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inlX_assoc,
      Linear.comp_units_smul, Linear.units_smul_comp, zero_comp, zero_add, comp_zero,
      reassoc_of% (Qφ_cJ (b := b))]
    have e : J.star ((c₀ b).f (N - r)) = J.star ((Q b).p.f (N - r)) ≫
        (J.star ((LTheory.sumInl b).f (N - r)) - J.star ((LTheory.sumInr b).f (N - r))) := by
      rw [c₀, comp_f, J.star_comp, sub_f_apply, J.star_sub]
    have hj : Z.j.f r ≫ Z.pD.f r = Z.j.f r := by rw [← comp_f, Z.j_comp_pD]
    rw [e]
    simp only [ιZk, LTheory.SymPoincare.neg, comp_f, neg_f_apply, Int.negOnePow_succ, kZ,
      Units.neg_smul, neg_comp, comp_neg, smul_neg, neg_neg, assoc, reassoc_of% hj]
  · apply biprod_ext_star (J := J)
    · simp only [star_comp_star_assoc, assoc]
      rw [tS_qK_sndX_fst, c, coneMap_f_sndX_assoc, c₁_f_fst]
      simp only [J.star_sub, J.star_neg, J.star_comp, sub_comp, neg_comp, assoc,
        star_fst_phiD_jj, star_snd_phiD_jj, comp_neg, star_sndX_phiT_fa,
        star_sndX_phiT_cyl_assoc, star_sndD_relTop_fold_assoc, zero_comp, comp_zero, neg_zero,
        sub_zero, neg_neg, relDuality_f, add_comp, comp_add, LTheory.cone.star_sndX_inrX_assoc,
        LTheory.cone.star_sndX_inlX_assoc, Linear.comp_units_smul, Linear.units_smul_comp, smul_zero,
        add_zero, ιZk, comp_f, reassoc_of% (relTop_pD Z r)]
      erw [star_sndD_relTop_fold_assoc]; simp only [neg_comp, comp_neg, neg_neg]
    · simp only [star_comp_star_assoc, assoc]
      rw [tS_qK_sndX_snd, c, coneMap_f_sndX_assoc, c₁_f_snd]
      simp only [J.star_sub, J.star_neg, J.star_comp, sub_comp, neg_comp, assoc,
        star_fst_phiD_jj, star_snd_phiD_jj, comp_neg, star_sndX_phiT_cyl_assoc, zero_comp,
        comp_zero, neg_zero, J.star_zero]

abbrev TΨ : Compression.dualComplex J (N + 1) X.D ⟶ LTheory.cone X.j := LTheory.transposeHom J (N + 1) (LTheory.relDuality X.δφ)

lemma fa_πW : fa Z X ≫ πW Z X = π X (uturn b Z) := by
  rw [fa, πW, π, coneMap_comp]
  apply coneMap_ext'
  · exact (Q b).p_idem
  · simp [na, add_comp]

lemma fb_πW : fb Z X ≫ πW Z X = π X (cyl b) := by
  rw [fb, πW, π, coneMap_comp]
  apply coneMap_ext'
  · exact (Q b).p_idem
  · simp [nb, add_comp]

lemma phiD_jj_πW : phiD Z X ≫ jj Z X ≫ πW Z X =
    Compression.dualHom J (N + 1) (Glue.ιW (σ (Q b)) X (uturn b Z) ≫ LTheory.sumInl (bb Z X) -
      Glue.ιW (σ (Q b)) X (cyl b) ≫ LTheory.sumInr (bb Z X)) ≫ TΨ X := by
  rw [phiD, sub_comp, assoc, assoc, assoc, assoc, inl_jj_assoc, inr_jj_assoc, fa_πW, fb_πW, phiT_comp_π, phiT_comp_π]
  simp only [sub_eq_add_neg, dualHom_add, dualHom_neg, dualHom_comp, add_comp, neg_comp, assoc]

lemma ιW_tS (m : ℤ) : (Glue.ιW (σ (Q b)) X (uturn b Z) ≫ LTheory.sumInl (bb Z X) -
    Glue.ιW (σ (Q b)) X (cyl b) ≫ LTheory.sumInr (bb Z X)).f m ≫ tS Z X m = (iK Z X).f m := by
  simp [tS, ta, tb, iK, sub_comp, Glue.ιW]

lemma right_square : Compression.dualHom J (N + 1) (iK Z X) ≫ TΨ X = lamT Z X ≫ πW Z X := by
  ext r
  simp only [comp_f, lamT_f, dualHom_f, assoc]
  rw [← comp_f (jj Z X) (πW Z X), ← comp_f (phiD Z X), phiD_jj_πW, comp_f, dualHom_f,
    star_comp_star_assoc, ιW_tS]

end UTurn

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRelNull
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V] [Linear ℚ V]

namespace UTurn

open Union

variable {B : LTheory.SymPoincare J N} {b : ∀ r, BinaryBicone (B.C.X r) (B.C.X r)} (Z : LTheory.PairOn B.neg)
  (X : LTheory.PairOn (Q b))

lemma pSW_idem : pSW Z X ≫ pSW Z X = pSW Z X := by
  ext n : 1
  apply biprod.hom_ext' <;> simp [pSW]

lemma pW_idem : pW Z X ≫ pW Z X = pW Z X := coneMap_idem _ (Q b).p_idem (pSW_idem Z X)

lemma pBc_idem : pBc b Z ≫ pBc b Z = pBc b Z := by
  refine coneMap_idem _ (Q b).p_idem ?_
  ext n : 1
  apply biprod.hom_ext' <;> simp [pSB]

lemma pcX_idem : pcX X ≫ pcX X = pcX X := coneMap_idem _ (Q b).p_idem X.pD_idem

lemma pcZ_idem : pcZ Z ≫ pcZ Z = pcZ Z := coneMap_idem _ B.neg.p_idem Z.pD_idem

lemma iK_kar : X.pD ≫ iK Z X ≫ pK Z X = iK Z X := by
  ext n
  simp [iK, pSK]

lemma qK_kar : pK Z X ≫ qK Z X ≫ pBc b Z = qK Z X := by
  rw [qK, coneMap_comp, coneMap_comp]
  apply coneMap_ext'
  · simp
  · ext n : 1
    apply biprod.hom_ext'
    · simp [pSK]
    · apply biprod.hom_ext' <;> simp [pSK, pSB]

lemma ιZk_kar : Z.pD ≫ ιZk Z X ≫ pW Z X = ιZk Z X := by
  ext n
  simp [ιZk, pSW]

lemma πW_kar : pW Z X ≫ πW Z X ≫ pcX X = πW Z X := by
  rw [πW, coneMap_comp, coneMap_comp]
  apply coneMap_ext'
  · simp
  · ext n : 1
    apply biprod.hom_ext' <;> simp [pSW]

lemma c_kar : pcZ Z ≫ c Z ≫ pBc b Z = c Z := by
  rw [c, coneMap_comp, coneMap_comp]
  apply coneMap_ext'
  · simp [c₀, LTheory.SymPoincare.neg]
  · ext n : 1
    simp [c₁, pSB]

lemma relDuality_Z_kar :
    Compression.dualHom J (N + 1) (pcZ Z) ≫ LTheory.relDuality Z.δφ ≫ Z.pD = LTheory.relDuality Z.δφ :=
  relDuality_kar Z.δφ Z.pD_idem _ Z.j_comp_pD B.neg.dualHom_p_comp_φ Z.δφ_kar

lemma relDuality_X_kar :
    Compression.dualHom J (N + 1) (pcX X) ≫ LTheory.relDuality X.δφ ≫ X.pD = LTheory.relDuality X.δφ :=
  relDuality_kar X.δφ X.pD_idem _ X.j_comp_pD (Q b).dualHom_p_comp_φ X.δφ_kar

lemma lL_kar : Compression.dualHom J (N + 1) (pBc b Z) ≫ lL Z ≫ Z.pD = lL Z := by
  have h1 : c Z ≫ pBc b Z = c Z := kar_right (pBc_idem Z) (c_kar Z)
  have h2 : LTheory.relDuality Z.δφ ≫ Z.pD = LTheory.relDuality Z.δφ := kar_right Z.pD_idem (relDuality_Z_kar Z)
  simp only [lL, assoc]
  rw [← assoc (Compression.dualHom J (N + 1) (pBc b Z)), ← dualHom_comp, h1, h2]

lemma TΨ_kar : Compression.dualHom J (N + 1) X.pD ≫ TΨ X ≫ pcX X = TΨ X :=
  transposeHom_kar (relDuality_X_kar X)

lemma isKarEquiv_lL : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (pBc b Z)) Z.pD (lL Z) :=
  (isKarEquiv_c Z).dualHom.comp Z.poincare (dualHom_idem (pBc_idem Z)) (dualHom_idem (pcZ_idem Z))
    Z.pD_idem

lemma isKarEquiv_TΨ : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) X.pD) (pcX X) (TΨ X) :=
  X.poincare.transposeHom (pcX_idem X) X.pD_idem

theorem isKarEquiv_lamT : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (pK Z X)) (pW Z X) (lamT Z X) :=
  isKarEquiv_middle (dualHom_idem (pBc_idem Z)) (dualHom_idem (pK_idem Z X))
    (dualHom_idem X.pD_idem) Z.pD_idem (pW_idem Z X) (pcX_idem X) (dualHom_kar (qK_kar Z X))
    (dualHom_kar (iK_kar Z X)) (ιZk_kar Z X) (πW_kar Z X) ((splitK Z X).dual J (N + 1))
    (splitW Z X) (lL_kar Z) (LTheory.KarSplit.lam_kar _ _ _ (pW_idem Z X) (jj_kar Z X) _ _) (TΨ_kar X)
    (left_square Z X) (right_square Z X) (isKarEquiv_lL Z) (isKarEquiv_TΨ X)

lemma pK_kK_kar_a : pK Z X ≫ ka Z X ≫ Glue.pU (σ (Q b)) X (uturn b Z) = ka Z X := by
  rw [ka, coneMap_comp, coneMap_comp]
  apply coneMap_ext'
  · simp
  · ext n : 1
    apply biprod.hom_ext'
    · simp [pSK, nka, Glue.pS]
    · apply biprod.hom_ext' <;> (simp [pSK, pSB, nka, Glue.pS, mB, inrD, PairSum.pD, comp_sub, sub_comp, comp_add, add_comp]; try abel)

lemma pK_kK_kar_b : pK Z X ≫ kb Z X ≫ Glue.pU (σ (Q b)) X (cyl b) = kb Z X := by
  rw [kb, coneMap_comp, coneMap_comp]
  apply coneMap_ext'
  · simp [LTheory.SymPoincare.sum, add_comp, comp_add]
    abel
  · ext n : 1
    apply biprod.hom_ext'
    · simp [pSK, nkb, Glue.pS]
    · apply biprod.hom_ext' <;> simp [pSK, pSB, nkb, Glue.pS, cyl_pD]

lemma inl_bd_p : LTheory.sumInl (bb Z X) ≫ (bd Z X).p =
    Glue.pU (σ (Q b)) X (uturn b Z) ≫ LTheory.sumInl (bb Z X) := by
  ext n : 1; exact inl_bd_p_f Z X n

lemma inr_bd_p : LTheory.sumInr (bb Z X) ≫ (bd Z X).p = Glue.pU (σ (Q b)) X (cyl b) ≫ LTheory.sumInr (bb Z X) := by
  ext n : 1; exact inr_bd_p_f Z X n

lemma kK_kar : pK Z X ≫ kK Z X ≫ (bd Z X).p = kK Z X := by
  simp (config := {proj := false}) only [kK, add_comp, comp_add, assoc, inl_bd_p, inr_bd_p]
  rw [reassoc_of% (pK_kK_kar_a Z X), reassoc_of% (pK_kK_kar_b Z X)]

lemma dualHom_bd_p_phiD : Compression.dualHom J (N + 1) (bd Z X).p ≫ phiD Z X = phiD Z X := by
  have ha : Compression.dualHom J (N + 1) (bd Z X).p ≫ Compression.dualHom J (N + 1) (LTheory.sumInl (bb Z X)) =
      Compression.dualHom J (N + 1) (LTheory.sumInl (bb Z X)) ≫
        Compression.dualHom J (N + 1) (Glue.pU (σ (Q b)) X (uturn b Z)) := by
    rw [← dualHom_comp, inl_bd_p, dualHom_comp]
  have hb : Compression.dualHom J (N + 1) (bd Z X).p ≫ Compression.dualHom J (N + 1) (LTheory.sumInr (bb Z X)) =
      Compression.dualHom J (N + 1) (LTheory.sumInr (bb Z X)) ≫ Compression.dualHom J (N + 1) (Glue.pU (σ (Q b)) X (cyl b)) := by
    rw [← dualHom_comp, inr_bd_p, dualHom_comp]
  rw [phiD, comp_sub, reassoc_of% ha, reassoc_of% hb, reassoc_of% (phiT_kar X (uturn b Z)),
    reassoc_of% (phiT_kar X (cyl b))]

theorem poincareT : LTheory.IsKarEquiv (Compression.dualHom J (N + 1 + 1) (LTheory.coneMap (bd Z X).p (pW Z X)
    (comm_of_kar (bd Z X).p_idem (pW_idem Z X) (jj_kar Z X)))) (pW Z X)
    (LTheory.relDuality (Homotopy.ofEq (jj_phiD_jj Z X))) :=
  (split Z X).isKarEquiv_relDuality (pK_idem Z X) (bd Z X).p_idem (pW_idem Z X) (kK_kar Z X)
    (jj_kar Z X) (phiD Z X) (jj_phiD_jj Z X) _ (dualHom_bd_p_phiD Z X) _ (fun _ _ ↦ rfl)
    (isKarEquiv_lamT Z X)

lemma sandL_eq (x y : ℤ) :
    (Compression.dualHom J N (fa Z X)).f x ≫ L X (uturn b Z) x y ≫ (fa Z X).f y =
      (Compression.dualHom J N (fb Z X)).f x ≫ L X (cyl b) x y ≫ (fb Z X).f y := by
  simp only [L, LTheory.conjL, Linear.smul_comp, Linear.comp_smul, dualHomotopy_hom, dualHom_f, assoc,
    Linear.comp_units_smul, Linear.units_smul_comp, star_fa_star_K'_assoc, star_fb_star_K'_assoc,
    K'_fa_f, K'_fb_f]

lemma sandUnion (r r' : ℤ) :
    (Compression.dualHom J (N + 1) (fa Z X)).f r ≫ (unionPhiTHomotopy X (uturn b Z)).hom r r' ≫
        (fa Z X).f r' =
      (Compression.dualHom J (N + 1) (fb Z X)).f r ≫ (unionPhiTHomotopy X (cyl b)).hom r r' ≫
        (fb Z X).f r' := by
  by_cases h : (ComplexShape.down ℤ).Rel r' r
  · rw [unionPhiTHomotopy_hom _ _ _ _ h, unionPhiTHomotopy_hom _ _ _ _ h]
    simp only [dualHom_f, assoc]
    erw [assoc, assoc, star_f_XIsoOfEq_assoc, star_f_XIsoOfEq_assoc, ← dualHom_f, ← dualHom_f, sandL_eq]; rfl
  · erw [Homotopy.zero _ r r' h, Homotopy.zero _ r r' h, zero_comp, comp_zero, zero_comp,
      comp_zero]

def Wd : Homotopy (bd Z X).φ (phiD Z X) :=
  LTheory.homotopyCongr
    ((((unionPhiTHomotopy X (uturn b Z)).compRight (LTheory.sumInl (bb Z X))).compLeft
        (Compression.dualHom J (N + 1) (LTheory.sumInl (bb Z X)))).add
      ((((unionPhiTHomotopy X (cyl b)).compRight (LTheory.sumInr (bb Z X))).compLeft
        (Compression.dualHom J (N + 1) (LTheory.sumInr (bb Z X)))).smul (-1 : ℤ)))
    (by simp [LTheory.SymPoincare.sum, LTheory.SymPoincare.neg]; rfl)
    (by rw [phiD, sub_eq_add_neg]; simp only [neg_one_zsmul, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg]; rfl)

lemma jj_Wd_jj (r r' : ℤ) :
    (Compression.dualHom J (N + 1) (jj Z X)).f r ≫ (Wd Z X).hom r r' ≫ (jj Z X).f r' = 0 := by
  have ea : (Compression.dualHom J (N + 1) (jj Z X)).f r ≫ (Compression.dualHom J (N + 1) (LTheory.sumInl (bb Z X))).f r =
      (Compression.dualHom J (N + 1) (fa Z X)).f r := by rw [← comp_f, ← dualHom_comp, inl_jj]
  have eb : (Compression.dualHom J (N + 1) (jj Z X)).f r ≫ (Compression.dualHom J (N + 1) (LTheory.sumInr (bb Z X))).f r =
      (Compression.dualHom J (N + 1) (fb Z X)).f r := by rw [← comp_f, ← dualHom_comp, inr_jj]
  simp only [Wd, homotopyCongr_hom, Homotopy.add_hom, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, Homotopy.smul, Pi.add_apply, comp_add, add_comp, assoc,
    Linear.smul_comp, Linear.comp_smul, neg_comp, comp_neg, reassoc_of% ea, reassoc_of% eb,
    inl_jj_f, inr_jj_f, sandUnion, neg_one_smul, add_neg_cancel]
  erw [Homotopy.compRight_hom, Homotopy.compRight_hom, reassoc_of% ea, reassoc_of% eb, assoc, assoc, inl_jj_f, inr_jj_f, sandUnion, add_neg_cancel]

theorem poincare : LTheory.IsKarEquiv (Compression.dualHom J (N + 1 + 1) (LTheory.coneMap (bd Z X).p (pW Z X)
    (comm_of_kar (bd Z X).p_idem (pW_idem Z X) (jj_kar Z X)))) (pW Z X)
    (LTheory.relDuality (Homotopy.ofEq (jj_bd_jj Z X))) :=
  (poincareT Z X).of_homotopy (LTheory.transportRelDualityHomotopy (Wd Z X)
    (Homotopy.ofEq (jj_bd_jj Z X)) (Homotopy.ofEq (jj_phiD_jj Z X))
    (fun r r' ↦ by rw [jj_Wd_jj]; simp [Homotopy.ofEq])).symm

lemma pW_support : LTheory.SupportedIn (pW Z X) 0 (N + 1 + 1) := by
  intro r hr
  rw [coneMap_f _ r (r - 1) (down_rel_pred r), (Q b).support (r - 1) (by omega)]
  simp [pSW, X.support r (by omega), Z.support r (by omega)]

def nullPair : LTheory.SymPair J (N + 1) where
  bd := bd Z X
  D := W' Z X
  pD := pW Z X
  pD_idem := pW_idem Z X
  support := pW_support Z X
  j := jj Z X
  j_kar := jj_kar Z X
  δφ := Homotopy.ofEq (jj_bd_jj Z X)
  δφ_kar r r' := by simp [Homotopy.ofEq]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    funext a b
    simp [Homotopy.ofEq, LTheory.transposeHomFamily]
  poincare := poincare Z X

theorem nullCobordant_bd : LTheory.NullCobordant (bd Z X) := ⟨nullPair Z X, rfl⟩

end UTurn

set_option maxHeartbeats 800000 in
theorem UTurn.cls_union_uturn {A : LTheory.InvCat} {N : ℤ} {B : LTheory.SymPoincare A.inv N}
    {b : ∀ r, BinaryBicone (B.C.X r) (B.C.X r)} (Z : LTheory.PairOn B.neg) (X : LTheory.PairOn (UTurn.Q b)) :
    LTheory.Lconc.cls (X.union (UTurn.uturn b Z)) = LTheory.Lconc.cls (X.union (UTurn.cyl b)) := by
  have h0 : LTheory.Lconc.cls (UTurn.Ua Z X) = LTheory.Lconc.cls (UTurn.Ub X) := by
    have h := (LTheory.Lconc.cls_sum (UTurn.Ua Z X) (UTurn.Ub X).neg (UTurn.bb Z X)).symm.trans
      (LTheory.Lconc.cls_eq_zero (UTurn.nullCobordant_bd Z X))
    rw [LTheory.Lconc.cls_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  have hUa : UTurn.Ua Z X = X.union (UTurn.uturn b Z) := by
    have hC : (UTurn.Ua Z X).C = (X.union (UTurn.uturn b Z)).C := rfl
    have hp : (UTurn.Ua Z X).p = (X.union (UTurn.uturn b Z)).p := rfl
    have hφ : (UTurn.Ua Z X).φ = (X.union (UTurn.uturn b Z)).φ := by ext r; rw [Union.union_φ_f]
    exact LTheory.SymPoincare.ext_of_φ hC (heq_of_eq hp) (heq_of_eq hφ)
  have hUb : UTurn.Ub X = X.union (UTurn.cyl b) := by
    have hC : (UTurn.Ub X).C = (X.union (UTurn.cyl b)).C := rfl
    have hp : (UTurn.Ub X).p = (X.union (UTurn.cyl b)).p := rfl
    have hφ : (UTurn.Ub X).φ = (X.union (UTurn.cyl b)).φ := by ext r; rw [Union.union_φ_f]
    exact LTheory.SymPoincare.ext_of_φ hC (heq_of_eq hp) (heq_of_eq hφ)
  rw [hUa, hUb] at h0
  exact h0

theorem UTurn.cls_union_uturn_eq {A : LTheory.InvCat} {N : ℤ} {B : LTheory.SymPoincare A.inv N}
    {b : ∀ r, BinaryBicone (B.C.X r) (B.C.X r)} (Z Z' : LTheory.PairOn B.neg) (X : LTheory.PairOn (UTurn.Q b)) :
    LTheory.Lconc.cls (X.union (UTurn.uturn b Z)) = LTheory.Lconc.cls (X.union (UTurn.uturn b Z')) := by
  rw [UTurn.cls_union_uturn, UTurn.cls_union_uturn]

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRelSum
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable [HasBinaryBiproducts V] [HasFiniteBiproducts V]

omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] in

lemma transposeHomFamily_conj₂ {C D : ChainComplex V ℤ} (a c : C ⟶ D)
    (h : ∀ i k, (Compression.dualComplex J N C).X i ⟶ C.X k) :
    LTheory.transposeHomFamily J N (C := D) (D := D) (fun i k ↦ (Compression.dualHom J N a).f i ≫ h i k ≫ c.f k) =
      fun i k ↦ (Compression.dualHom J N c).f i ≫ LTheory.transposeHomFamily J N h i k ≫ a.f k := by
  funext r r'
  simp only [LTheory.transposeHomFamily, dualHom_f, J.star_comp, J.star_star, bidual_hom_f,
    Linear.units_smul_comp, Linear.comp_units_smul, assoc, f_comp_eqToHom a (sub_sub_cancel N r')]

namespace UnionSum

open Union UTurn

variable (B : LTheory.SymPoincare J N) in

abbrev bQ (r : ℤ) : BinaryBicone (B.C.X r) (B.C.X r) := BinaryBiproduct.bicone _ _

variable {B : LTheory.SymPoincare J N} (Y : LTheory.PairOn B) (Y₂ : LTheory.PairOn B.neg) (Z : LTheory.PairOn B.neg)

abbrev XS : LTheory.PairOn (Q (bQ B)) where
  D := PairSum.D Y Y₂
  pD := PairSum.pD Y Y₂
  pD_idem := PairSum.pD_idem Y Y₂
  support := PairSum.pD_support Y Y₂
  j := PairSum.j Y Y₂ (bQ B)
  j_kar := PairSum.j_kar Y Y₂ (bQ B)
  δφ := PairSum.δφ Y Y₂ (bQ B)
  δφ_kar := PairSum.δφ_kar Y Y₂ (bQ B)
  symm := PairSum.δφ_symm Y Y₂ (bQ B)
  poincare := PairSum.poincare Y Y₂ (bQ B)

abbrev bY := PairSum.bD Y Y₂

abbrev bZ := PairSum.bD Z (Zn Z)

abbrev uL := Glue.u (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)

abbrev u₁ := Glue.u (σ B) Y Z

abbrev u₂ := Glue.u (σ B.neg) Y₂ (Zn Z)

def π₁ : Glue.S (XS Y Y₂) (uturn (bQ B) Z) ⟶ Glue.S Y Z :=
  LTheory.sumFst (Glue.bS (XS Y Y₂) (uturn (bQ B) Z)) ≫ LTheory.sumFst (bY Y Y₂) ≫ LTheory.sumInl (Glue.bS Y Z) +
    LTheory.sumSnd (Glue.bS (XS Y Y₂) (uturn (bQ B) Z)) ≫ LTheory.sumFst (bZ Z) ≫ LTheory.sumInr (Glue.bS Y Z)

def π₂ : Glue.S (XS Y Y₂) (uturn (bQ B) Z) ⟶ Glue.S Y₂ (Zn Z) :=
  LTheory.sumFst (Glue.bS (XS Y Y₂) (uturn (bQ B) Z)) ≫ LTheory.sumSnd (bY Y Y₂) ≫ LTheory.sumInl (Glue.bS Y₂ (Zn Z)) +
    LTheory.sumSnd (Glue.bS (XS Y Y₂) (uturn (bQ B) Z)) ≫ LTheory.sumSnd (bZ Z) ≫ LTheory.sumInr (Glue.bS Y₂ (Zn Z))

def ι₁ : Glue.S Y Z ⟶ Glue.S (XS Y Y₂) (uturn (bQ B) Z) :=
  LTheory.sumFst (Glue.bS Y Z) ≫ LTheory.sumInl (bY Y Y₂) ≫ LTheory.sumInl (Glue.bS (XS Y Y₂) (uturn (bQ B) Z)) +
    LTheory.sumSnd (Glue.bS Y Z) ≫ LTheory.sumInl (bZ Z) ≫ LTheory.sumInr (Glue.bS (XS Y Y₂) (uturn (bQ B) Z))

def ι₂ : Glue.S Y₂ (Zn Z) ⟶ Glue.S (XS Y Y₂) (uturn (bQ B) Z) :=
  LTheory.sumFst (Glue.bS Y₂ (Zn Z)) ≫ LTheory.sumInr (bY Y Y₂) ≫ LTheory.sumInl (Glue.bS (XS Y Y₂) (uturn (bQ B) Z)) +
    LTheory.sumSnd (Glue.bS Y₂ (Zn Z)) ≫ LTheory.sumInr (bZ Z) ≫ LTheory.sumInr (Glue.bS (XS Y Y₂) (uturn (bQ B) Z))

lemma Qp_fst : (Q (bQ B)).p ≫ LTheory.sumFst (bQ B) = LTheory.sumFst (bQ B) ≫ B.p := by simp [LTheory.SymPoincare.sum]

lemma Qp_snd : (Q (bQ B)).p ≫ LTheory.sumSnd (bQ B) = LTheory.sumSnd (bQ B) ≫ B.p := by simp [LTheory.SymPoincare.sum, LTheory.SymPoincare.neg]

lemma inl_Qp : LTheory.sumInl (bQ B) ≫ (Q (bQ B)).p = B.p ≫ LTheory.sumInl (bQ B) := by simp [LTheory.SymPoincare.sum]

lemma inr_Qp : LTheory.sumInr (bQ B) ≫ (Q (bQ B)).p = B.p ≫ LTheory.sumInr (bQ B) := by simp [LTheory.SymPoincare.sum, LTheory.SymPoincare.neg]

lemma comm₁ : LTheory.sumFst (bQ B) ≫ u₁ Y Z = uL Y Y₂ Z ≫ π₁ Y Y₂ Z := by
  simp only [Glue.u, π₁, Glue.β, comp_add, add_comp, assoc, sumInl_sumFst_assoc,
    sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
    add_zero, zero_add, Glue.jY]
  rw [← assoc (σ B).ιB, ← assoc (σ (Q (bQ B))).ιB]
  simp [Union.σ, LTheory.BdSplit.ofRight, XS, LTheory.PairOn.sum, PairSum.j, uturn, add_comp, reassoc_of% (Qp_fst (B := B))]

lemma comm₂ : LTheory.sumSnd (bQ B) ≫ u₂ Y₂ Z = uL Y Y₂ Z ≫ π₂ Y Y₂ Z := by
  simp only [Glue.u, π₂, Glue.β, comp_add, add_comp, assoc, sumInl_sumFst_assoc,
    sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
    add_zero, zero_add, Glue.jY]
  rw [← assoc (σ B.neg).ιB, ← assoc (σ (Q (bQ B))).ιB]
  simp [Union.σ, LTheory.BdSplit.ofRight, XS, LTheory.PairOn.sum, PairSum.j, uturn, add_comp, reassoc_of% (Qp_snd (B := B))]

lemma comm₁' : LTheory.sumInl (bQ B) ≫ uL Y Y₂ Z = u₁ Y Z ≫ ι₁ Y Y₂ Z := by
  simp only [Glue.u, ι₁, Glue.β, comp_add, add_comp, assoc, sumInl_sumFst_assoc,
    sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
    add_zero, zero_add, Glue.jY]
  simp [Union.σ, LTheory.BdSplit.ofRight, XS, LTheory.PairOn.sum, PairSum.j, uturn, add_comp, reassoc_of% (inl_Qp (B := B))]

lemma comm₂' : LTheory.sumInr (bQ B) ≫ uL Y Y₂ Z = u₂ Y₂ Z ≫ ι₂ Y Y₂ Z := by
  simp only [Glue.u, ι₂, Glue.β, comp_add, add_comp, assoc, sumInl_sumFst_assoc,
    sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
    add_zero, zero_add, Glue.jY]
  simp [Union.σ, LTheory.BdSplit.ofRight, XS, LTheory.PairOn.sum, PairSum.j, uturn, add_comp, reassoc_of% (inr_Qp (B := B))]

variable [Linear ℚ V]

def e₁ : LTheory.cone (uL Y Y₂ Z) ⟶ LTheory.cone (u₁ Y Z) := LTheory.coneMap (LTheory.sumFst (bQ B)) (π₁ Y Y₂ Z) (comm₁ Y Y₂ Z)

def e₂ : LTheory.cone (uL Y Y₂ Z) ⟶ LTheory.cone (u₂ Y₂ Z) := LTheory.coneMap (LTheory.sumSnd (bQ B)) (π₂ Y Y₂ Z) (comm₂ Y Y₂ Z)

def f₁ : LTheory.cone (u₁ Y Z) ⟶ LTheory.cone (uL Y Y₂ Z) := LTheory.coneMap (LTheory.sumInl (bQ B)) (ι₁ Y Y₂ Z) (comm₁' Y Y₂ Z)

def f₂ : LTheory.cone (u₂ Y₂ Z) ⟶ LTheory.cone (uL Y Y₂ Z) := LTheory.coneMap (LTheory.sumInr (bQ B)) (ι₂ Y Y₂ Z) (comm₂' Y Y₂ Z)

abbrev c (r : ℤ) : BinaryBicone ((LTheory.cone (u₁ Y Z)).X r) ((LTheory.cone (u₂ Y₂ Z)).X r) :=
  BinaryBiproduct.bicone _ _

abbrev Tgt : LTheory.SymPoincare J (N + 1) := (Y.union Z).sum (Y₂.union (Zn Z)) (c Y Y₂ Z)

def E : LTheory.cone (uL Y Y₂ Z) ⟶ LTheory.sumComplex (c Y Y₂ Z) :=
  e₁ Y Y₂ Z ≫ LTheory.sumInl (c Y Y₂ Z) + e₂ Y Y₂ Z ≫ LTheory.sumInr (c Y Y₂ Z)

def Einv : LTheory.sumComplex (c Y Y₂ Z) ⟶ LTheory.cone (uL Y Y₂ Z) :=
  LTheory.sumFst (c Y Y₂ Z) ≫ f₁ Y Y₂ Z + LTheory.sumSnd (c Y Y₂ Z) ≫ f₂ Y Y₂ Z

lemma πι_total (n : ℤ) :
    (π₁ Y Y₂ Z).f n ≫ (ι₁ Y Y₂ Z).f n + (π₂ Y Y₂ Z).f n ≫ (ι₂ Y Y₂ Z).f n = 𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp [π₁, π₂, ι₁, ι₂]

@[simp]
lemma ι₁_π₁_f (n : ℤ) : (ι₁ Y Y₂ Z).f n ≫ (π₁ Y Y₂ Z).f n = 𝟙 _ := by
  apply biprod.hom_ext' <;> simp [π₁, ι₁]

@[simp] lemma ι₁_π₁_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} Y Z n)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.ι₁.{_lu0, _lu1} Y Y₂ Z) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.π₁.{_lu0, _lu1} Y Y₂ Z) n) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.ι₁_π₁_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ι₁_π₂_f (n : ℤ) : (ι₁ Y Y₂ Z).f n ≫ (π₂ Y Y₂ Z).f n = 0 := by
  apply biprod.hom_ext' <;> simp [π₂, ι₁]

@[simp] lemma ι₁_π₂_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} Y₂ (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z) n)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.ι₁.{_lu0, _lu1} Y Y₂ Z) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.π₂.{_lu0, _lu1} Y Y₂ Z) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.ι₁_π₂_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ι₂_π₁_f (n : ℤ) : (ι₂ Y Y₂ Z).f n ≫ (π₁ Y Y₂ Z).f n = 0 := by
  apply biprod.hom_ext' <;> simp [π₁, ι₂]

@[simp] lemma ι₂_π₁_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} Y Z n)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.ι₂.{_lu0, _lu1} Y Y₂ Z) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.π₁.{_lu0, _lu1} Y Y₂ Z) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.ι₂_π₁_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ι₂_π₂_f (n : ℤ) : (ι₂ Y Y₂ Z).f n ≫ (π₂ Y Y₂ Z).f n = 𝟙 _ := by
  apply biprod.hom_ext' <;> simp [π₂, ι₂]

@[simp] lemma ι₂_π₂_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (n : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} Y₂ (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z) n)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.ι₂.{_lu0, _lu1} Y Y₂ Z) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.π₂.{_lu0, _lu1} Y Y₂ Z) n) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.ι₂_π₂_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma E_Einv : E Y Y₂ Z ≫ Einv Y Y₂ Z = 𝟙 _ := by
  ext n
  apply ext_from_X (uL Y Y₂ Z) (n - 1) n (down_rel_pred n)
  · simp [E, Einv, e₁, e₂, f₁, f₂]
    rw [← assoc, ← assoc, ← add_comp, biprod.total, id_comp]
  · simp [E, Einv, e₁, e₂, f₁, f₂]
    rw [← assoc, ← assoc, ← add_comp, πι_total]
    erw [id_comp]

lemma Einv_E : Einv Y Y₂ Z ≫ E Y Y₂ Z = 𝟙 _ := by
  ext n : 1
  apply biprod.hom_ext'
  · apply ext_from_X (u₁ Y Z) (n - 1) n (down_rel_pred n)
    · simp [E, Einv, e₁, e₂, f₁, f₂]; erw [comp_id]
    · simp [E, Einv, e₁, e₂, f₁, f₂]; erw [comp_id]
  · apply ext_from_X (u₂ Y₂ Z) (n - 1) n (down_rel_pred n)
    · simp [E, Einv, e₁, e₂, f₁, f₂]; erw [comp_id]
    · simp [E, Einv, e₁, e₂, f₁, f₂]; erw [comp_id]

lemma π₁_pS : π₁ Y Y₂ Z ≫ Glue.pS Y Z = Glue.pS (XS Y Y₂) (uturn (bQ B) Z) ≫ π₁ Y Y₂ Z := by
  ext n : 1
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
    simp [π₁, Glue.pS, XS, LTheory.PairOn.sum, PairSum.pD, uturn]

lemma π₂_pS : π₂ Y Y₂ Z ≫ Glue.pS Y₂ (Zn Z) = Glue.pS (XS Y Y₂) (uturn (bQ B) Z) ≫ π₂ Y Y₂ Z := by
  ext n : 1
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
    simp [π₂, Glue.pS, XS, LTheory.PairOn.sum, PairSum.pD, uturn]

lemma e₁_pU : e₁ Y Y₂ Z ≫ Glue.pU (σ B) Y Z =
    Glue.pU (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₁ Y Y₂ Z := by
  rw [e₁, coneMap_comp, coneMap_comp]
  exact coneMap_ext' _ _ (Qp_fst (B := B)).symm (π₁_pS Y Y₂ Z)

lemma e₂_pU : e₂ Y Y₂ Z ≫ Glue.pU (σ B.neg) Y₂ (Zn Z) =
    Glue.pU (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₂ Y Y₂ Z := by
  rw [e₂, coneMap_comp, coneMap_comp]
  exact coneMap_ext' _ _ (Qp_snd (B := B)).symm (π₂_pS Y Y₂ Z)

lemma E_p : E Y Y₂ Z ≫ (Tgt Y Y₂ Z).p = ((XS Y Y₂).union (uturn (bQ B) Z)).p ≫ E Y Y₂ Z := by
  dsimp only [Tgt, LTheory.SymPoincare.sum]; rw [E]; erw [union_p, union_p, union_p]
  erw [add_comp, comp_add, comp_add, comp_add]; repeat erw [assoc]
  erw [sumInl_sumFst_assoc, sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc,
    zero_comp, comp_zero, zero_comp, comp_zero, add_zero, zero_add,
    reassoc_of% (e₁_pU Y Y₂ Z), reassoc_of% (e₂_pU Y Y₂ Z)]; rfl

lemma ιW_e₁ : Glue.ιW (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₁ Y Y₂ Z =
    LTheory.sumFst (bY Y Y₂) ≫ Glue.ιW (σ B) Y Z := by
  rw [Glue.ιW, assoc, e₁, Glue.inr_coneMap, ← assoc, Glue.ιW]
  simp [π₁]

lemma ιW_e₂ : Glue.ιW (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₂ Y Y₂ Z =
    LTheory.sumSnd (bY Y Y₂) ≫ Glue.ιW (σ B.neg) Y₂ (Zn Z) := by
  rw [Glue.ιW, assoc, e₂, Glue.inr_coneMap, ← assoc, Glue.ιW]
  simp [π₂]

lemma ιY_e₁ : Glue.ιY (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₁ Y Y₂ Z =
    LTheory.sumFst (bZ Z) ≫ Glue.ιY (σ B) Y Z := by
  rw [Glue.ιY, assoc, e₁, Glue.inr_coneMap, ← assoc, Glue.ιY]
  simp [π₁]

lemma ιY_e₂ : Glue.ιY (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₂ Y Y₂ Z =
    LTheory.sumSnd (bZ Z) ≫ Glue.ιY (σ B.neg) Y₂ (Zn Z) := by
  rw [Glue.ιY, assoc, e₂, Glue.inr_coneMap, ← assoc, Glue.ιY]
  simp [π₂]

lemma K'_e₁ (x y : ℤ) : (Glue.K' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom x y ≫
    (e₁ Y Y₂ Z).f y = (LTheory.sumFst (bQ B)).f x ≫ (Glue.K' (σ B) Y Z).hom x y := by
  by_cases h : (ComplexShape.down ℤ).Rel y x
  · rw [K'_hom_eq _ _ _ _ h, K'_hom_eq _ _ _ _ h, e₁, inlX_coneMap_f]
  · rw [K'_hom_eq_zero _ _ _ _ h, K'_hom_eq_zero _ _ _ _ h, zero_comp, comp_zero]

lemma K'_e₂ (x y : ℤ) : (Glue.K' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom x y ≫
    (e₂ Y Y₂ Z).f y = (LTheory.sumSnd (bQ B)).f x ≫ (Glue.K' (σ B.neg) Y₂ (Zn Z)).hom x y := by
  by_cases h : (ComplexShape.down ℤ).Rel y x
  · rw [K'_hom_eq _ _ _ _ h, K'_hom_eq _ _ _ _ h, e₂, inlX_coneMap_f]
  · rw [K'_hom_eq_zero _ _ _ _ h, K'_hom_eq_zero _ _ _ _ h, zero_comp, comp_zero]

lemma β'_e₁ : Glue.β' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₁ Y Y₂ Z =
    LTheory.sumFst (bQ B) ≫ Glue.β' (σ B) Y Z := by
  rw [Glue.β', assoc, ιW_e₁, Glue.β', β_eq, β_eq, assoc, assoc]
  have hj : (XS Y Y₂).j = PairSum.j Y Y₂ (bQ B) := rfl
  simp (config := {proj := false}) only [hj, ← assoc, PairSum.j_fst, Qp_fst]

lemma β'_e₂ : Glue.β' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₂ Y Y₂ Z =
    LTheory.sumSnd (bQ B) ≫ Glue.β' (σ B.neg) Y₂ (Zn Z) := by
  rw [Glue.β', assoc, ιW_e₂, Glue.β', β_eq, β_eq, assoc, assoc]
  have hj : (XS Y Y₂).j = PairSum.j Y Y₂ (bQ B) := rfl
  simp (config := {proj := false}) only [hj, ← assoc, PairSum.j_snd, Qp_snd]

lemma c'_e₁ : Glue.c' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₁ Y Y₂ Z =
    LTheory.sumFst (bQ B) ≫ Glue.c' (σ B) Y Z := by
  rw [Glue.c', assoc, ιY_e₁, Glue.c', Glue.jY, Glue.jY]
  simp only [uturn, ← assoc, PairSum.j_fst]

lemma c'_e₂ : Glue.c' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z) ≫ e₂ Y Y₂ Z =
    LTheory.sumSnd (bQ B) ≫ Glue.c' (σ B.neg) Y₂ (Zn Z) := by
  rw [Glue.c', assoc, ιY_e₂, Glue.c', Glue.jY, Glue.jY]
  simp only [uturn, ← assoc, PairSum.j_snd]

section Forms

variable (m x y : ℤ)

@[simp]
lemma ιW_f_e₁_f : (Glue.ιW (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m ≫ (e₁ Y Y₂ Z).f m =
    (LTheory.sumFst (bY Y Y₂)).f m ≫ (Glue.ιW (σ B) Y Z).f m := by rw [← comp_f, ιW_e₁, comp_f]

@[simp]
lemma ιW_f_e₂_f : (Glue.ιW (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m ≫ (e₂ Y Y₂ Z).f m =
    (LTheory.sumSnd (bY Y Y₂)).f m ≫ (Glue.ιW (σ B.neg) Y₂ (Zn Z)).f m := by rw [← comp_f, ιW_e₂, comp_f]

@[simp]
lemma ιY_f_e₁_f : (Glue.ιY (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m ≫ (e₁ Y Y₂ Z).f m =
    (LTheory.sumFst (bZ Z)).f m ≫ (Glue.ιY (σ B) Y Z).f m := by rw [← comp_f, ιY_e₁, comp_f]

@[simp]
lemma ιY_f_e₂_f : (Glue.ιY (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m ≫ (e₂ Y Y₂ Z).f m =
    (LTheory.sumSnd (bZ Z)).f m ≫ (Glue.ιY (σ B.neg) Y₂ (Zn Z)).f m := by rw [← comp_f, ιY_e₂, comp_f]

@[simp]
lemma β'_f_e₁_f : (Glue.β' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m ≫ (e₁ Y Y₂ Z).f m =
    (LTheory.sumFst (bQ B)).f m ≫ (Glue.β' (σ B) Y Z).f m := by rw [← comp_f, β'_e₁, comp_f]

@[simp]
lemma β'_f_e₂_f : (Glue.β' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m ≫ (e₂ Y Y₂ Z).f m =
    (LTheory.sumSnd (bQ B)).f m ≫ (Glue.β' (σ B.neg) Y₂ (Zn Z)).f m := by rw [← comp_f, β'_e₂, comp_f]

@[simp]
lemma c'_f_e₁_f : (Glue.c' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m ≫ (e₁ Y Y₂ Z).f m =
    (LTheory.sumFst (bQ B)).f m ≫ (Glue.c' (σ B) Y Z).f m := by rw [← comp_f, c'_e₁, comp_f]

@[simp]
lemma c'_f_e₂_f : (Glue.c' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m ≫ (e₂ Y Y₂ Z).f m =
    (LTheory.sumSnd (bQ B)).f m ≫ (Glue.c' (σ B.neg) Y₂ (Zn Z)).f m := by rw [← comp_f, c'_e₂, comp_f]

@[simp]
lemma K'_e₁_f : (Glue.K' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom x y ≫
    (e₁ Y Y₂ Z).f y = (LTheory.sumFst (bQ B)).f x ≫ (Glue.K' (σ B) Y Z).hom x y := K'_e₁ Y Y₂ Z x y

@[simp]
lemma K'_e₂_f : (Glue.K' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom x y ≫
    (e₂ Y Y₂ Z).f y = (LTheory.sumSnd (bQ B)).f x ≫ (Glue.K' (σ B.neg) Y₂ (Zn Z)).hom x y :=
  K'_e₂ Y Y₂ Z x y

@[simp]
lemma star_e₁_star_ιW : J.star ((e₁ Y Y₂ Z).f m) ≫
    J.star ((Glue.ιW (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m) =
      J.star ((Glue.ιW (σ B) Y Z).f m) ≫ J.star ((LTheory.sumFst (bY Y Y₂)).f m) := by
  rw [← J.star_comp, ← J.star_comp, ιW_f_e₁_f]

@[simp] lemma star_e₁_star_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂)) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.e₁.{_lu0, _lu1} Y Y₂ Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B))) (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) Y Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bY.{_lu0, _lu1} Y Y₂)) m)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.star_e₁_star_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_e₂_star_ιW : J.star ((e₂ Y Y₂ Z).f m) ≫
    J.star ((Glue.ιW (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m) =
      J.star ((Glue.ιW (σ B.neg) Y₂ (Zn Z)).f m) ≫ J.star ((LTheory.sumSnd (bY Y Y₂)).f m) := by
  rw [← J.star_comp, ← J.star_comp, ιW_f_e₂_f]

@[simp] lemma star_e₂_star_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂)) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.e₂.{_lu0, _lu1} Y Y₂ Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B))) (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) Y₂ (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z)) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bY.{_lu0, _lu1} Y Y₂)) m)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.star_e₂_star_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_e₁_star_ιY : J.star ((e₁ Y Y₂ Z).f m) ≫
    J.star ((Glue.ιY (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m) =
      J.star ((Glue.ιY (σ B) Y Z).f m) ≫ J.star ((LTheory.sumFst (bZ Z)).f m) := by
  rw [← J.star_comp, ← J.star_comp, ιY_f_e₁_f]

@[simp] lemma star_e₁_star_ιY_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.e₁.{_lu0, _lu1} Y Y₂ Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B))) (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) Y Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bZ.{_lu0, _lu1} Z)) m)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.star_e₁_star_ιY.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_e₂_star_ιY : J.star ((e₂ Y Y₂ Z).f m) ≫
    J.star ((Glue.ιY (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m) =
      J.star ((Glue.ιY (σ B.neg) Y₂ (Zn Z)).f m) ≫ J.star ((LTheory.sumSnd (bZ Z)).f m) := by
  rw [← J.star_comp, ← J.star_comp, ιY_f_e₂_f]

@[simp] lemma star_e₂_star_ιY_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.e₂.{_lu0, _lu1} Y Y₂ Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B))) (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) Y₂ (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z)) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bZ.{_lu0, _lu1} Z)) m)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.star_e₂_star_ιY.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_e₁_star_β' : J.star ((e₁ Y Y₂ Z).f m) ≫
    J.star ((Glue.β' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m) =
      J.star ((Glue.β' (σ B) Y Z).f m) ≫ J.star ((LTheory.sumFst (bQ B)).f m) := by
  rw [← J.star_comp, ← J.star_comp, β'_f_e₁_f]

@[simp]
lemma star_e₂_star_β' : J.star ((e₂ Y Y₂ Z).f m) ≫
    J.star ((Glue.β' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m) =
      J.star ((Glue.β' (σ B.neg) Y₂ (Zn Z)).f m) ≫ J.star ((LTheory.sumSnd (bQ B)).f m) := by
  rw [← J.star_comp, ← J.star_comp, β'_f_e₂_f]

@[simp]
lemma star_e₁_star_c' : J.star ((e₁ Y Y₂ Z).f m) ≫
    J.star ((Glue.c' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m) =
      J.star ((Glue.c' (σ B) Y Z).f m) ≫ J.star ((LTheory.sumFst (bQ B)).f m) := by
  rw [← J.star_comp, ← J.star_comp, c'_f_e₁_f]

@[simp] lemma star_e₁_star_c'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B m)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.e₁.{_lu0, _lu1} Y Y₂ Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.c'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B))) (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.c'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) Y Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B)) m)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.star_e₁_star_c'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_e₂_star_c' : J.star ((e₂ Y Y₂ Z).f m) ≫
    J.star ((Glue.c' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).f m) =
      J.star ((Glue.c' (σ B.neg) Y₂ (Zn Z)).f m) ≫ J.star ((LTheory.sumSnd (bQ B)).f m) := by
  rw [← J.star_comp, ← J.star_comp, c'_f_e₂_f]

@[simp] lemma star_e₂_star_c'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (m : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B m)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.e₂.{_lu0, _lu1} Y Y₂ Z) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.c'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B))) (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) m)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.c'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) Y₂ (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z)) m)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B)) m)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.star_e₂_star_c'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_e₁_star_K' : J.star ((e₁ Y Y₂ Z).f y) ≫
    J.star ((Glue.K' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom x y) =
      J.star ((Glue.K' (σ B) Y Z).hom x y) ≫ J.star ((LTheory.sumFst (bQ B)).f x) := by
  rw [← J.star_comp, ← J.star_comp, K'_e₁_f]

@[simp] lemma star_e₁_star_K'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (x y : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B x)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.e₁.{_lu0, _lu1} Y Y₂ Z) y)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B))) (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) x y)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} B) Y Z) x y)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B)) x)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.star_e₁_star_K'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_e₂_star_K' : J.star ((e₂ Y Y₂ Z).f y) ≫
    J.star ((Glue.K' (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom x y) =
      J.star ((Glue.K' (σ B.neg) Y₂ (Zn Z)).hom x y) ≫ J.star ((LTheory.sumSnd (bQ B)).f x) := by
  rw [← J.star_comp, ← J.star_comp, K'_e₂_f]

@[simp] lemma star_e₂_star_K'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (x y : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B x)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.UnionSum.e₂.{_lu0, _lu1} Y Y₂ Z) y)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.UTurn.Q.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B))) (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z)) x y)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.K'.{_lu0, _lu1} (HSFormal.LTheory.Union.σ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) Y₂ (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z)) x y)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B)) x)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.star_e₂_star_K'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end Forms

lemma Hns₁₁ (a b : ℤ) : (Compression.dualHom J N (e₁ Y Y₂ Z)).f a ≫
    (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom a b ≫ (e₁ Y Y₂ Z).f b =
      (Glue.Hns (σ B) Y Z).hom a b := by
  rw [Glue.Hns_hom, Glue.Hns_hom]
  simp only [HW_hom, HY_hom, G_hom, dualHom_f, comp_add, add_comp, assoc, dualHomotopy_hom,
    Linear.comp_units_smul, Linear.units_smul_comp, neg_f_apply, J.star_neg, neg_comp, comp_neg,
    star_e₁_star_ιW_assoc, star_e₁_star_ιY_assoc, star_e₁_star_K'_assoc, star_e₁_star_c'_assoc,
    ιW_f_e₁_f, ιY_f_e₁_f, β'_f_e₁_f, K'_e₁_f]
  simp [XS, LTheory.PairOn.sum, PairSum.δφ_hom, uturn, LTheory.SymPoincare.sum]

lemma Hns₁₂ (a b : ℤ) : (Compression.dualHom J N (e₁ Y Y₂ Z)).f a ≫
    (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom a b ≫ (e₂ Y Y₂ Z).f b = 0 := by
  rw [Glue.Hns_hom]
  simp only [HW_hom, HY_hom, G_hom, dualHom_f, comp_add, add_comp, assoc, dualHomotopy_hom,
    Linear.comp_units_smul, Linear.units_smul_comp, neg_f_apply, J.star_neg, neg_comp, comp_neg,
    star_e₁_star_ιW_assoc, star_e₁_star_ιY_assoc, star_e₁_star_K'_assoc, star_e₁_star_c'_assoc,
    ιW_f_e₂_f, ιY_f_e₂_f, β'_f_e₂_f, K'_e₂_f]
  simp [XS, LTheory.PairOn.sum, PairSum.δφ_hom, uturn, LTheory.SymPoincare.sum]

lemma Hns₂₁ (a b : ℤ) : (Compression.dualHom J N (e₂ Y Y₂ Z)).f a ≫
    (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom a b ≫ (e₁ Y Y₂ Z).f b = 0 := by
  rw [Glue.Hns_hom]
  simp only [HW_hom, HY_hom, G_hom, dualHom_f, comp_add, add_comp, assoc, dualHomotopy_hom,
    Linear.comp_units_smul, Linear.units_smul_comp, neg_f_apply, J.star_neg, neg_comp, comp_neg,
    star_e₂_star_ιW_assoc, star_e₂_star_ιY_assoc, star_e₂_star_K'_assoc, star_e₂_star_c'_assoc,
    ιW_f_e₁_f, ιY_f_e₁_f, β'_f_e₁_f, K'_e₁_f]
  simp [XS, LTheory.PairOn.sum, PairSum.δφ_hom, uturn, LTheory.SymPoincare.sum]

lemma Hns₂₂ (a b : ℤ) : (Compression.dualHom J N (e₂ Y Y₂ Z)).f a ≫
    (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom a b ≫ (e₂ Y Y₂ Z).f b =
      (Glue.Hns (σ B.neg) Y₂ (Zn Z)).hom a b := by
  rw [Glue.Hns_hom, Glue.Hns_hom]
  simp only [HW_hom, HY_hom, G_hom, dualHom_f, comp_add, add_comp, assoc, dualHomotopy_hom,
    Linear.comp_units_smul, Linear.units_smul_comp, neg_f_apply, J.star_neg, neg_comp, comp_neg,
    star_e₂_star_ιW_assoc, star_e₂_star_ιY_assoc, star_e₂_star_K'_assoc, star_e₂_star_c'_assoc,
    ιW_f_e₂_f, ιY_f_e₂_f, β'_f_e₂_f, K'_e₂_f]
  simp [XS, LTheory.PairOn.sum, PairSum.δφ_hom, uturn, LTheory.SymPoincare.sum]

lemma THns_block {U₁ U₂ : ChainComplex V ℤ} (x : LTheory.cone (uL Y Y₂ Z) ⟶ U₁)
    (y : LTheory.cone (uL Y Y₂ Z) ⟶ U₂) (a b : ℤ) :
    (Compression.dualHom J N x).f a ≫ (LTheory.transposeHomotopy J N
      (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z))).hom a b ≫ y.f b =
    LTheory.transposeHomFamily J N (C := U₂) (D := U₁) (fun i k ↦ (Compression.dualHom J N y).f i ≫
      (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom i k ≫ x.f k) a b := by
  simp only [transposeHomotopy_hom, LTheory.transposeHomFamily, dualHom_f, J.star_comp, J.star_star,
    bidual_hom_f, Linear.units_smul_comp, Linear.comp_units_smul, assoc,
    f_comp_eqToHom y (sub_sub_cancel N b)]

omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] [Linear ℚ V] in
lemma transposeHomFamily_zero' {C D : ChainComplex V ℤ} :
    LTheory.transposeHomFamily J N (C := C) (D := D) (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by
  funext r r'
  simp [LTheory.transposeHomFamily]

lemma δφZ₁₁ (a b : ℤ) : (Compression.dualHom J N (e₁ Y Y₂ Z)).f a ≫
    (Glue.δφZ (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom a b ≫ (e₁ Y Y₂ Z).f b =
      (Glue.δφZ (σ B) Y Z).hom a b := by
  have e : (fun i k ↦ (Compression.dualHom J N (e₁ Y Y₂ Z)).f i ≫
      (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom i k ≫ (e₁ Y Y₂ Z).f k) =
        (Glue.Hns (σ B) Y Z).hom := funext₂ (Hns₁₁ Y Y₂ Z)
  rw [δφZ_hom, δφZ_hom, Linear.smul_comp, Linear.comp_smul, add_comp, comp_add, Hns₁₁,
    THns_block, e, transposeHomotopy_hom]

lemma δφZ₂₂ (a b : ℤ) : (Compression.dualHom J N (e₂ Y Y₂ Z)).f a ≫
    (Glue.δφZ (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom a b ≫ (e₂ Y Y₂ Z).f b =
      (Glue.δφZ (σ B.neg) Y₂ (Zn Z)).hom a b := by
  have e : (fun i k ↦ (Compression.dualHom J N (e₂ Y Y₂ Z)).f i ≫
      (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom i k ≫ (e₂ Y Y₂ Z).f k) =
        (Glue.Hns (σ B.neg) Y₂ (Zn Z)).hom := funext₂ (Hns₂₂ Y Y₂ Z)
  rw [δφZ_hom, δφZ_hom, Linear.smul_comp, Linear.comp_smul, add_comp, comp_add, Hns₂₂,
    THns_block, e, transposeHomotopy_hom]

lemma δφZ₁₂ (a b : ℤ) : (Compression.dualHom J N (e₁ Y Y₂ Z)).f a ≫
    (Glue.δφZ (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom a b ≫ (e₂ Y Y₂ Z).f b = 0 := by
  have e : (fun i k ↦ (Compression.dualHom J N (e₂ Y Y₂ Z)).f i ≫
      (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom i k ≫ (e₁ Y Y₂ Z).f k) =
        fun _ _ ↦ 0 := funext₂ (Hns₂₁ Y Y₂ Z)
  rw [δφZ_hom, Linear.smul_comp, Linear.comp_smul, add_comp, comp_add, Hns₁₂,
    THns_block, e, transposeHomFamily_zero', zero_add, smul_zero]

lemma δφZ₂₁ (a b : ℤ) : (Compression.dualHom J N (e₂ Y Y₂ Z)).f a ≫
    (Glue.δφZ (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom a b ≫ (e₁ Y Y₂ Z).f b = 0 := by
  have e : (fun i k ↦ (Compression.dualHom J N (e₁ Y Y₂ Z)).f i ≫
      (Glue.Hns (σ (Q (bQ B))) (XS Y Y₂) (uturn (bQ B) Z)).hom i k ≫ (e₂ Y Y₂ Z).f k) =
        fun _ _ ↦ 0 := funext₂ (Hns₁₂ Y Y₂ Z)
  rw [δφZ_hom, Linear.smul_comp, Linear.comp_smul, add_comp, comp_add, Hns₂₁,
    THns_block, e, transposeHomFamily_zero', zero_add, smul_zero]

lemma φ₁₁ : Compression.dualHom J (N + 1) (e₁ Y Y₂ Z) ≫ ((XS Y Y₂).union (uturn (bQ B) Z)).φ ≫
    e₁ Y Y₂ Z = (Y.union Z).φ := by
  ext r
  erw [comp_f, comp_f, dualHom_f, union_φ_f, union_φ_f]; simp only [LTheory.relTop]
  erw [assoc, star_f_XIsoOfEq_assoc, ← dualHom_f, δφZ₁₁]

lemma φ₁₁_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.u₁.{_lu0, _lu1} Y Z)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.UnionSum.e₁.{_lu0, _lu1} Y Y₂ Z)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.PairOn.union.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UnionSum.e₁.{_lu0, _lu1} Y Y₂ Z) h))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.PairOn.union.{_lu0, _lu1} Y Z)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.φ₁₁.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact (congrArg (CategoryTheory.CategoryStruct.comp _) (CategoryTheory.Category.assoc _ _ _).symm).trans _e
lemma φ₂₂ : Compression.dualHom J (N + 1) (e₂ Y Y₂ Z) ≫ ((XS Y Y₂).union (uturn (bQ B) Z)).φ ≫
    e₂ Y Y₂ Z = (Y₂.union (Zn Z)).φ := by
  ext r
  erw [comp_f, comp_f, dualHom_f, union_φ_f, union_φ_f]; simp only [LTheory.relTop]
  erw [assoc, star_f_XIsoOfEq_assoc, ← dualHom_f, δφZ₂₂]

lemma φ₂₂_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.u₂.{_lu0, _lu1} Y₂ Z)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.UnionSum.e₂.{_lu0, _lu1} Y Y₂ Z)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.PairOn.union.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UnionSum.e₂.{_lu0, _lu1} Y Y₂ Z) h))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.PairOn.union.{_lu0, _lu1} Y₂ (HSFormal.LTheory.UTurn.Zn.{_lu0, _lu1} Z))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.φ₂₂.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact (congrArg (CategoryTheory.CategoryStruct.comp _) (CategoryTheory.Category.assoc _ _ _).symm).trans _e
lemma φ₁₂ : Compression.dualHom J (N + 1) (e₁ Y Y₂ Z) ≫ ((XS Y Y₂).union (uturn (bQ B) Z)).φ ≫
    e₂ Y Y₂ Z = 0 := by
  ext r
  erw [comp_f, comp_f, dualHom_f, union_φ_f]; simp only [LTheory.relTop, zero_f]
  erw [assoc, star_f_XIsoOfEq_assoc, ← dualHom_f, δφZ₁₂, comp_zero]

lemma φ₁₂_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.u₂.{_lu0, _lu1} Y₂ Z)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.UnionSum.e₁.{_lu0, _lu1} Y Y₂ Z)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.PairOn.union.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UnionSum.e₂.{_lu0, _lu1} Y Y₂ Z) h))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.φ₁₂.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact (congrArg (CategoryTheory.CategoryStruct.comp _) (CategoryTheory.Category.assoc _ _ _).symm).trans _e
lemma φ₂₁ : Compression.dualHom J (N + 1) (e₂ Y Y₂ Z) ≫ ((XS Y Y₂).union (uturn (bQ B) Z)).φ ≫
    e₁ Y Y₂ Z = 0 := by
  ext r
  erw [comp_f, comp_f, dualHom_f, union_φ_f]; simp only [LTheory.relTop, zero_f]
  erw [assoc, star_f_XIsoOfEq_assoc, ← dualHom_f, δφZ₂₁, comp_zero]

lemma φ₂₁_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] {B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} B) (Y₂ Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] {Z_1 : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.u₁.{_lu0, _lu1} Y Z)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.UnionSum.e₂.{_lu0, _lu1} Y Y₂ Z)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.PairOn.union.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.XS.{_lu0, _lu1} Y Y₂) (HSFormal.LTheory.UTurn.uturn.{_lu0, _lu1} (HSFormal.LTheory.UnionSum.bQ.{_lu0, _lu1} B) Z))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.UnionSum.e₁.{_lu0, _lu1} Y Y₂ Z) h))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.UnionSum.φ₂₁.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact (congrArg (CategoryTheory.CategoryStruct.comp _) (CategoryTheory.Category.assoc _ _ _).symm).trans _e
lemma E_φ : Compression.dualHom J (N + 1) (E Y Y₂ Z) ≫ ((XS Y Y₂).union (uturn (bQ B) Z)).φ ≫ E Y Y₂ Z =
    (Tgt Y Y₂ Z).φ := by
  let Φ : Compression.dualComplex J (N + 1) (LTheory.cone (uL Y Y₂ Z)) ⟶ LTheory.cone (uL Y Y₂ Z) :=
    ((XS Y Y₂).union (uturn (bQ B) Z)).φ
  change Compression.dualHom J (N + 1) (E Y Y₂ Z) ≫ Φ ≫ E Y Y₂ Z = (Tgt Y Y₂ Z).φ
  have h11 : Compression.dualHom J (N + 1) (e₁ Y Y₂ Z) ≫ Φ ≫ e₁ Y Y₂ Z = (Y.union Z).φ := φ₁₁ Y Y₂ Z
  have h22 : Compression.dualHom J (N + 1) (e₂ Y Y₂ Z) ≫ Φ ≫ e₂ Y Y₂ Z = (Y₂.union (Zn Z)).φ := φ₂₂ Y Y₂ Z
  have h12 : Compression.dualHom J (N + 1) (e₁ Y Y₂ Z) ≫ Φ ≫ e₂ Y Y₂ Z = 0 := φ₁₂ Y Y₂ Z
  have h21 : Compression.dualHom J (N + 1) (e₂ Y Y₂ Z) ≫ Φ ≫ e₁ Y Y₂ Z = 0 := φ₂₁ Y Y₂ Z
  simp only [E, dualHom_add, dualHom_comp, add_comp, comp_add, assoc,
    reassoc_of% h11, reassoc_of% h12, reassoc_of% h21, reassoc_of% h22,
    zero_comp, comp_zero, add_zero, zero_add]
  rfl

def isometry : ((XS Y Y₂).union (uturn (bQ B) Z)).HomotopyIsometry (Tgt Y Y₂ Z) :=
  LTheory.SymPoincare.HomotopyIsometry.ofIso ⟨E Y Y₂ Z, Einv Y Y₂ Z, E_Einv Y Y₂ Z, Einv_E Y Y₂ Z⟩
    (E_p Y Y₂ Z) (E_φ Y Y₂ Z)

end UnionSum

theorem UnionSum.cls_union_sum {A : LTheory.InvCat} {N : ℤ} {B : LTheory.SymPoincare A.inv N} (Y : LTheory.PairOn B)
    (Y₂ Z : LTheory.PairOn B.neg) :
    LTheory.Lconc.cls ((UnionSum.XS Y Y₂).union (UTurn.uturn (UnionSum.bQ B) Z)) =
      LTheory.Lconc.cls (Y.union Z) + LTheory.Lconc.cls (Y₂.union (UTurn.Zn Z)) := by
  rw [LTheory.Lconc.cls_eq_of_isometry (UnionSum.isometry Y Y₂ Z)]; erw [LTheory.Lconc.cls_sum]

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRel
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory

noncomputable section

variable {A : LTheory.InvCat} {N : ℤ} {B : LTheory.SymPoincare A.inv N}

theorem unionRel_key (Y : LTheory.PairOn B) (Y₂ Z Z' : LTheory.PairOn B.neg) :
    LTheory.Lconc.cls (Y.union Z) + LTheory.Lconc.cls (Y₂.union (UTurn.Zn Z)) =
      LTheory.Lconc.cls (Y.union Z') + LTheory.Lconc.cls (Y₂.union (UTurn.Zn Z')) := by
  rw [← UnionSum.cls_union_sum, ← UnionSum.cls_union_sum]
  exact UTurn.cls_union_uturn_eq Z Z' (UnionSum.XS Y Y₂)

theorem PairOn.unionRel (Y Y' : LTheory.PairOn B) (Z : LTheory.PairOn B.neg) :
    LTheory.Lconc.cls (Y.union Z) - LTheory.Lconc.cls (Y'.union Z) =
      LTheory.Lconc.cls (Y.union Y'.toPair.neg.toPairOn) := by
  have h₁ := unionRel_key Y' Y'.toPair.neg.toPairOn Z Y'.toPair.neg.toPairOn
  have h₂ := unionRel_key Y Y'.toPair.neg.toPairOn Z Y'.toPair.neg.toPairOn
  have d₁ : LTheory.Lconc.cls (Y'.union Y'.toPair.neg.toPairOn) = 0 := LTheory.Lconc.cls_union_neg_self Y'
  have d₂ : LTheory.Lconc.cls (Y'.toPair.neg.toPairOn.union (UTurn.Zn Y'.toPair.neg.toPairOn)) = 0 :=
    LTheory.Lconc.cls_union_neg_self _
  rw [d₁, d₂, add_zero] at h₁
  rw [d₂, add_zero] at h₂
  rw [eq_sub_of_add_eq h₂, eq_neg_of_add_eq_zero_left h₁]
  abel

theorem unionRel (A : LTheory.InvCat) (N : ℤ) : LTheory.UnionRel A N := by
  intro Y Y' Z hYZ hY'Z hYY'
  rcases Y with ⟨bY, _, _, _, _, _, _, _, _, _, _⟩
  rcases Y' with ⟨bY', _, _, _, _, _, _, _, _, _, _⟩
  rcases Z with ⟨bZ, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hYZ hY'Z hYY'
  subst hYZ
  have hB : bY' = bY := by
    rw [← LTheory.SymPoincare.neg_neg bY', ← LTheory.SymPoincare.neg_neg bY]
    exact congrArg LTheory.SymPoincare.neg hY'Z.symm
  subst hB
  exact LTheory.PairOn.unionRel _ _ _

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1.H1 := fun A N ↦ OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.unionRel A N
