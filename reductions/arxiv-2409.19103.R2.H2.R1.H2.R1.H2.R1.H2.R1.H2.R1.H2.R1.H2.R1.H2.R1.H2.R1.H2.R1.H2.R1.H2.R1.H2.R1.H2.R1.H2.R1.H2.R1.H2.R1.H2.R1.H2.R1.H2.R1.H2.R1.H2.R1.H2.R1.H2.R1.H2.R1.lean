import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Geometry.Cannon.Modulus.LocalSubdisk ===
section
section
noncomputable section
open Set Metric MeasureTheory
open scoped BigOperators OnePoint
namespace CannonRadialEnergy
lemma local_subdisk (c p : ℂ) {r R K : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hnear : dist c p ≤ r+K*R) :
    ∃ q : ℂ,ball q (min r R)⊆ball c r ∧
      ball q (min r R)⊆ball p ((K+2)*R) := by
  let s:=min r R
  have hs : 0 ≤ s:=le_min hr hR
  have hsr : s ≤ r:=min_le_left _ _
  have hsR : s ≤ R:=min_le_right _ _
  have hn : ¬Disjoint (closedBall c (r-s)) (closedBall p (K*R+s)) := by
    rw [disjoint_closedBall_closedBall_iff (sub_nonneg.mpr hsr) (by positivity)]
    linarith
  obtain ⟨q,hqc,hqp⟩:=Set.not_disjoint_iff_nonempty_inter.mp hn
  refine ⟨q,?_,?_⟩
  · intro x hx
    have ht:=dist_triangle x q c
    have hx':=mem_ball.mp hx
    have hq':=mem_closedBall.mp hqc
    apply mem_ball.mpr
    linarith
  · intro x hx
    have ht:=dist_triangle x q p
    have hx':=mem_ball.mp hx
    have hq':=mem_closedBall.mp hqp
    apply mem_ball.mpr
    nlinarith
theorem local_disjoint_disk_square_budget {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (r : ι → ℝ) (p : ℂ) {R K : ℝ}
    (hr : ∀ i,0 ≤ r i) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hdisj : Pairwise (fun i j=> Disjoint (ball (c i) (r i)) (ball (c j) (r j))))
    (hnear : ∀ i,dist (c i) p ≤ r i+K*R) :
    (∑ i,(min (r i) R)^2) ≤ (K+2)^2*R^2 := by
  choose q hqc hqp using fun i=> local_subdisk (c i) p (hr i) hR hK (hnear i)
  have h:=disjoint_disk_square_budget q (fun i=> min (r i) R) p
    (fun i=> le_min (hr i) hR) (by positivity)
    (fun i j hij=> (hdisj hij).mono (hqc i) (hqc j)) hqp
  convert h using 1
  ring
theorem active_local_disk_square_budget {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (r : ι → ℝ) (p : ℂ) (active : ι → Prop) [DecidablePred active]
    {R K : ℝ} (hr : ∀ i,0 ≤ r i) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hdisj : Pairwise (fun i j=> Disjoint (ball (c i) (r i)) (ball (c j) (r j))))
    (hnear : ∀ i,active i → dist (c i) p ≤ r i+K*R) :
    (∑ i,if active i then (min (r i) R)^2 else 0) ≤ (K+2)^2*R^2 := by
  have h:=local_disjoint_disk_square_budget (fun i : {i // active i}=> c i)
    (fun i=> r i) p (fun i=> hr i) hR hK
    (fun i j hij=> hdisj (Subtype.val_injective.ne hij)) (fun i=> hnear i i.property)
  have he : (∑ i ∈ Finset.univ.filter active,(min (r i) R)^2)=
      ∑ i : {i // active i},(min (r i) R)^2 :=
    Finset.sum_subtype _ (by simp) _
  rw [←he,Finset.sum_filter] at h
  exact h
end CannonRadialEnergy
namespace CannonLocalPacking
open scoped Classical
lemma compact_subset_closedBall_of_frontier_subset {K : Set ℂ} (hK : IsCompact K)
    (c : ℂ) (R : ℝ) (hfront : frontier K ⊆ closedBall c R) :
    K ⊆ closedBall c R := by
  intro z hz
  have hd : DiffContOnCl ℂ (fun w : ℂ=>w-c) K :=
    (differentiable_id.sub_const c).diffContOnCl
  have h:=Complex.norm_le_of_forall_mem_frontier_norm_le hK.isBounded hd
    (fun w hw=>by simpa only [mem_closedBall,dist_eq_norm] using hfront hw)
    (subset_closure hz)
  simpa only [mem_closedBall,dist_eq_norm] using h
lemma tile_ball_dichotomy {K : Set ℂ} (hK : IsClosed K) (p : ℂ) (R : ℝ)
    (hmeet : (K∩closedBall p R).Nonempty) :
    (frontier K∩closedBall p R).Nonempty ∨ closedBall p R ⊆ interior K := by
  by_cases hf : (frontier K∩closedBall p R).Nonempty
  · exact Or.inl hf
  right
  have hsub : closedBall p R ⊆ interior K∪Kᶜ := by
    intro x hx
    by_cases hxK : x∈K
    · left
      by_contra hn
      exact hf ⟨x,⟨subset_closure hxK,hn⟩,hx⟩
    · exact Or.inr hxK
  obtain hi|ho:=(convex_closedBall p R).isPreconnected.subset_or_subset
    isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono interior_subset Subset.rfl) hsub
  · exact hi
  · obtain ⟨x,hxK,hxp⟩:=hmeet
    exact (ho hxp hxK).elim
lemma tile_max_disk_control {ν : Type*} (c : ν → ℂ) (r : ν → ℝ)
    (V : Set ν) (s : ν) {K : Set ℂ} (hK : IsCompact K)
    (hmax : ∀ j∈V,r j ≤ r s)
    (hpair : ∀ j∈V,dist (c j) (c s) ≤ r j+r s)
    (hfront : ∀ x∈frontier K,∃ j∈V,x∈closedBall (c j) (r j)) :
    K⊆closedBall (c s) (3*r s) := by
  apply compact_subset_closedBall_of_frontier_subset hK
  intro x hx
  obtain ⟨j,hj,hxj⟩:=hfront x hx
  have ht:=dist_triangle x (c j) (c s)
  have hm:=hmax j hj
  have hp:=hpair j hj
  have hxj':=mem_closedBall.mp hxj
  apply mem_closedBall.mpr
  linarith
lemma frontier_disk_charge {ν : Type*} (c : ν → ℂ) (r : ν → ℝ)
    (V : Set ν) (s : ν) (hs : s∈V) (p : ℂ) {R : ℝ}
    (hpair : ∀ j∈V,dist (c j) (c s) ≤ r j+r s)
    {K : Set ℂ} (hfront : ∀ x∈frontier K,∃ j∈V,x∈closedBall (c j) (r j))
    (hmeet : (frontier K∩closedBall p R).Nonempty) :
    ∃ j∈V,dist (c j) p ≤ r j+3*R ∧ min (r s) R ≤ min (r j) R := by
  obtain ⟨x,hxK,hxp⟩:=hmeet
  obtain ⟨j,hj,hxj⟩:=hfront x hxK
  have hxp':=mem_closedBall.mp hxp
  have hxj':=mem_closedBall.mp hxj
  by_cases hjR : r j ≤ R
  · refine ⟨s,hs,?_,le_rfl⟩
    have ht:=dist_triangle (c s) (c j) p
    have ht':=dist_triangle (c j) x p
    have hp:=hpair j hj
    rw [dist_comm (c j) (c s)] at hp
    rw [dist_comm (c j) x] at ht'
    linarith
  · refine ⟨j,hj,?_,?_⟩
    · have ht:=dist_triangle (c j) x p
      rw [dist_comm (c j) x] at ht
      have hR : 0 ≤ R:=(dist_nonneg.trans hxp')
      linarith
    · rw [min_eq_right (le_of_not_ge hjR)]
      exact min_le_right _ _
lemma clipped_tile_control {ν : Type*} (c : ν → ℂ) (r : ν → ℝ)
    (V : Set ν) (s : ν) {K : Set ℂ} (hK : IsCompact K)
    (hmax : ∀ j∈V,r j ≤ r s)
    (hpair : ∀ j∈V,dist (c j) (c s) ≤ r j+r s)
    (hfront : ∀ x∈frontier K,∃ j∈V,x∈closedBall (c j) (r j))
    (p : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    K∩closedBall p R⊆closedBall (if r s ≤ R then c s else p) (3*min (r s) R) := by
  by_cases hr : r s ≤ R
  · rw [if_pos hr,min_eq_left hr]
    exact inter_subset_left.trans (tile_max_disk_control c r V s hK hmax hpair hfront)
  · rw [if_neg hr,min_eq_right (le_of_not_ge hr)]
    exact inter_subset_right.trans (closedBall_subset_closedBall (by linarith))
end CannonLocalPacking
namespace CannonLocalPacking
open scoped Classical
lemma sum_indicator_le_one {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    {A : ℝ} (hA : 0 ≤ A) (hP : ∀ i j,P i → P j → i=j) :
    (∑ i,if P i then A else 0) ≤ A := by
  classical
  by_cases h : ∃ i,P i
  · obtain ⟨i,hi⟩:=h
    have he : (∑ j,if P j then A else 0)=A := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        have hj : ¬P j:=fun hj=>hji (hP j i hj hi)
        simp [hj]
      · simp
    exact he.le
  · have hn : ∀ i,¬P i:=by simpa only [not_exists] using h
    simpa [hn] using hA
lemma incidence_sum_le {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (V : κ → Finset ν) (g : ν → ℝ) (hg : ∀ j,0 ≤ g j) (D : ℕ)
    (hinc : ∀ j,(Finset.univ.filter (fun d=>j∈V d)).card ≤ D) :
    (∑ d,∑ j∈V d,g j) ≤ (D:ℝ)*∑ j,g j := by
  classical
  have hs (d : κ) : (∑ j∈V d,g j)=∑ j,if j∈V d then g j else 0 := by simp
  simp_rw [hs]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hinc j) (hg j)
theorem local_active_tile_square_budget {κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq ν] (c : ν → ℂ) (r : ν → ℝ) (hr : ∀ j,0 ≤ r j)
    (V : κ → Finset ν) (s : κ → ν) (hs : ∀ d,s d∈V d)
    (K : κ → Set ℂ) (hclosed : ∀ d,IsClosed (K d))
    (htile : Pairwise (fun d e=>Disjoint (interior (K d)) (interior (K e))))
    (hpair : ∀ d,∀ j∈V d,dist (c j) (c (s d)) ≤ r j+r (s d))
    (hfront : ∀ d,∀ x∈frontier (K d),∃ j∈V d,x∈closedBall (c j) (r j))
    (hdisj : Pairwise (fun i j=>Disjoint (ball (c i) (r i)) (ball (c j) (r j))))
    (p : ℂ) {R : ℝ} (hR : 0 ≤ R) (D : ℕ)
    (hinc : ∀ j,(Finset.univ.filter (fun d=>j∈V d)).card ≤ D) :
    (∑ d,if (K d∩closedBall p R).Nonempty then (min (r (s d)) R)^2 else 0) ≤
      (25*(D:ℝ)+1)*R^2 := by
  classical
  let near : ν → Prop:=fun j=>dist (c j) p ≤ r j+3*R
  let g : ν → ℝ:=fun j=>if near j then (min (r j) R)^2 else 0
  let whole : κ → Prop:=fun d=>closedBall p R⊆interior (K d)
  have hg : ∀ j,0 ≤ g j:=by intro j; dsimp [g]; split_ifs <;> positivity
  have hnear : (∑ j,g j) ≤ 25*R^2 := by
    have hh:=CannonRadialEnergy.active_local_disk_square_budget c r p near hr hR
      (show (0:ℝ) ≤ 3 by norm_num) hdisj (fun _ hj=>hj)
    norm_num [g] at hh ⊢
    exact hh
  have hw : (∑ d,if whole d then R^2 else 0) ≤ R^2 := by
    apply sum_indicator_le_one whole (sq_nonneg R)
    intro d e hd he
    by_contra hde
    have hpd:=hd (mem_closedBall_self hR)
    have hpe:=he (mem_closedBall_self hR)
    exact Set.disjoint_left.mp (htile hde) hpd hpe
  have hf (d : κ) :
      (if (K d∩closedBall p R).Nonempty then (min (r (s d)) R)^2 else 0) ≤
        (∑ j∈V d,g j)+(if whole d then R^2 else 0) := by
    have hsg : 0 ≤ ∑ j∈V d,g j:=Finset.sum_nonneg (fun j _=>hg j)
    have hwi : 0 ≤ if whole d then R^2 else 0:=by split_ifs <;> positivity
    by_cases ha : (K d∩closedBall p R).Nonempty
    · rw [if_pos ha]
      obtain hb|hb:=tile_ball_dichotomy (hclosed d) p R ha
      · obtain ⟨j,hj,hjn,hle⟩:=frontier_disk_charge c r (V d) (s d) (hs d) p
          (hpair d) (hfront d) hb
        have hle': (min (r (s d)) R)^2 ≤ (min (r j) R)^2:=
          pow_le_pow_left₀ (le_min (hr _) hR) hle 2
        have hgj : g j=(min (r j) R)^2:=if_pos hjn
        have hsum:=Finset.single_le_sum (fun j _=>hg j) hj
        rw [hgj] at hsum
        exact (hle'.trans hsum).trans (le_add_of_nonneg_right hwi)
      · have hb' : whole d:=hb
        rw [if_pos hb']
        have hle:=pow_le_pow_left₀ (le_min (hr (s d)) hR) (min_le_right (r (s d)) R) 2
        exact hle.trans (le_add_of_nonneg_left hsg)
    · rw [if_neg ha]
      exact add_nonneg hsg hwi
  calc
    _ ≤ ∑ d,((∑ j∈V d,g j)+(if whole d then R^2 else 0)) :=
      Finset.sum_le_sum (fun d _=>hf d)
    _ = (∑ d,∑ j∈V d,g j)+(∑ d,if whole d then R^2 else 0) := Finset.sum_add_distrib
    _ ≤ (D:ℝ)*(∑ j,g j)+R^2 := add_le_add (incidence_sum_le V g hg D hinc) hw
    _ ≤ (D:ℝ)*(25*R^2)+R^2 := by gcongr
    _ = _ := by ring
end CannonLocalPacking
namespace CannonTileTopology
open CannonLocalPacking
open scoped Classical
theorem selected_tile_budget {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (V : κ → Finset ν) (hV : ∀ d,(V d).Nonempty) (pole : ν)
    (K : κ → Set ℂ) (hc : ∀ d,pole∉V d → IsCompact (K d))
    (hd : Pairwise fun d e=>Disjoint (interior (K d)) (interior (K e)))
    (c : ν → ℂ) (r : ν → ℝ) (hr : ∀ j,0≤r j)
    (hdisj : Pairwise fun i j=>Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hfront : ∀ d,pole∉V d → ∀ x∈frontier (K d),∃ j∈V d,x∈closedBall (c j) (r j))
    (hpair : ∀ d,pole∉V d → ∀ i∈V d,∀ j∈V d,dist (c i) (c j)≤r i+r j)
    (D : ℕ) (hinc : ∀ j,(Finset.univ.filter (fun d=>j∈V d)).card≤D) :
    ∃ s : κ → ν,(∀ d,s d∈V d) ∧
      (∀ d,pole∉V d → K d⊆closedBall (c (s d)) (3*r (s d))) ∧
      (∀ p : ℂ,∀ R : ℝ,0≤R →
        (∑ d,if pole∉V d ∧ (K d∩closedBall p R).Nonempty then (min (r (s d)) R)^2 else 0)
          ≤(25*(D:ℝ)+1)*R^2) ∧
      (Finset.univ.filter (fun d=>¬pole∉V d)).card≤D := by
  classical
  have hm (d : κ) : ∃ j∈V d,∀ i∈V d,r i≤r j := Finset.exists_max_image (V d) r (hV d)
  choose s hs hm using hm
  refine ⟨s,hs,?_,?_,?_⟩
  · intro d hdp
    exact tile_max_disk_control c r (V d) (s d) (hc d hdp) (hm d)
      (fun j hj=>hpair d hdp j hj (s d) (hs d)) (hfront d hdp)
  · intro p R hR
    let good : κ → Prop:=fun d=>pole∉V d
    have hi (j : ν) :
        (Finset.univ.filter (fun d : {d // good d}=>j∈V d.val)).card≤D := by
      have he : (Finset.univ.filter (fun d : {d // good d}=>j∈V d.val)).card=
          (Finset.univ.filter (fun d : κ=>good d ∧ j∈V d)).card := by
        apply Finset.card_bij (fun d _=>d.val)
        · intro d hd
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hd ⊢
          exact ⟨d.property,hd⟩
        · intro d hd e he hde
          exact Subtype.ext hde
        · intro d hd
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hd
          exact ⟨⟨d,hd.1⟩,by simpa using hd.2,rfl⟩
      rw [he]
      apply (Finset.card_le_card (show Finset.univ.filter (fun d=>good d ∧ j∈V d)⊆
        Finset.univ.filter (fun d=>j∈V d) from ?_)).trans (hinc j)
      intro d hd
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
        (Finset.mem_filter.mp hd).2.2
    have hh:=local_active_tile_square_budget c r hr (fun d : {d // good d}=>V d.val)
      (fun d=>s d.val) (fun d=>hs d.val) (fun d=>K d.val) (fun d=>(hc d.val d.property).isClosed)
      (fun d e hde=>hd (Subtype.val_injective.ne hde))
      (fun d j hj=>hpair d.val d.property j hj (s d.val) (hs d.val))
      (fun d=>hfront d.val d.property) hdisj p hR D hi
    have he : (∑ d∈Finset.univ.filter good,
        if (K d∩closedBall p R).Nonempty then (min (r (s d)) R)^2 else 0)=
        ∑ d : {d // good d},if (K d.val∩closedBall p R).Nonempty then (min (r (s d.val)) R)^2 else 0 :=
      Finset.sum_subtype _ (by simp) _
    rw [←he,Finset.sum_filter] at hh
    simpa only [good,ite_and] using hh
  · simpa only [not_not] using hinc pole
end CannonTileTopology
namespace CannonTileTopology
open Topology CannonMobius
open scoped Classical
theorem pole_chart_tile_budget {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (V : κ → Finset ν) (hV : ∀ d,(V d).Nonempty) (pole : ν)
    (K : κ → Set (OnePoint ℂ)) (hclosed : ∀ d,IsClosed (K d))
    (hd : Pairwise fun d e=>Disjoint (interior (K d)) (interior (K e)))
    (z : ν → ℂ) (ρ : ν → ℝ) (hρ : ∀ j,0<ρ j)
    (hsep : ∀ i j,i≠j → ρ i+ρ j≤dist (z i) (z j))
    (hfront : ∀ d,frontier (K d)⊆⋃ j∈V d,((↑) '' closedBall (z j) (ρ j) : Set (OnePoint ℂ)))
    (hpair : ∀ d,∀ i∈V d,∀ j∈V d,i≠j → dist (z i) (z j)=ρ i+ρ j)
    (hpinc : ∀ d,(z pole:OnePoint ℂ)∈K d → pole∈V d)
    (N : OnePoint ℂ ≃ₜ OnePoint ℂ) (hN : N∈biholomorphic) (hpole : N (z pole)=∞)
    (D : ℕ) (hinc : ∀ j,(Finset.univ.filter (fun d=>j∈V d)).card≤D) :
    let T : κ → Set ℂ:=fun d=>((↑) : ℂ → OnePoint ℂ) ⁻¹' (N '' K d)
    ∃ c : κ → ℂ,∃ r : κ → ℝ,∃ s : κ → ν,
      (∀ d,s d∈V d) ∧ (∀ d,0≤r d) ∧
      (∀ d,pole∉V d → T d⊆closedBall (c d) (3*r d)) ∧
      (∀ p : ℂ,∀ R : ℝ,0≤R →
        (∑ d,if pole∉V d ∧ (T d∩closedBall p R).Nonempty then (min (r d) R)^2 else 0)
          ≤(25*(D:ℝ)+1)*R^2) ∧
      (Finset.univ.filter (fun d=>¬pole∉V d)).card≤D := by
  classical
  dsimp only
  let T : κ → Set ℂ:=fun d=>((↑) : ℂ → OnePoint ℂ) ⁻¹' (N '' K d)
  obtain ⟨c₀,r₀,hr₀,hb₀,hc₀,hd₀⟩:=finite_packing_at_vertex z ρ hρ hsep N hN pole hpole
  let c : ν → ℂ:=fun j=>if h:j=pole then 0 else c₀ ⟨j,h⟩
  let r : ν → ℝ:=fun j=>if h:j=pole then 0 else r₀ ⟨j,h⟩
  have hr (j : ν) : 0≤r j := by
    dsimp [r]
    split_ifs with h
    · exact le_rfl
    · exact (hr₀ ⟨j,h⟩).le
  have hc (j : ν) (hj : j≠pole) :
      N '' ((↑) '' closedBall (z j) (ρ j) : Set (OnePoint ℂ))=(↑) '' closedBall (c j) (r j) := by
    simpa only [c,r,dif_neg hj] using hc₀ ⟨j,hj⟩
  have hdisj : Pairwise fun i j=>Disjoint (ball (c i) (r i)) (ball (c j) (r j)) := by
    intro i j hij
    by_cases hi : i=pole
    · simp [r,hi]
    by_cases hj : j=pole
    · simp [r,hj]
    simpa only [c,r,dif_neg hi,dif_neg hj] using
      hd₀ (show (⟨i,hi⟩ : {j // j≠pole})≠⟨j,hj⟩ from fun h=>hij (congrArg Subtype.val h))
  have hTc (d : κ) (hdp : pole∉V d) : IsCompact (T d) := by
    apply compact_trace (N.isClosedMap _ (hclosed d))
    rintro ⟨x,hx,he⟩
    have hex : x=(z pole:OnePoint ℂ):=N.injective (he.trans hpole.symm)
    subst x
    exact hdp (hpinc d hx)
  have hTd : Pairwise fun d e=>Disjoint (interior (T d)) (interior (T e)) := by
    intro d e hde
    have hh := (hd hde).image N.injective.injOn (subset_univ _) (subset_univ _)
    rw [N.image_interior,N.image_interior] at hh
    have hh':=hh.preimage ((↑) : ℂ → OnePoint ℂ)
    rw [OnePoint.isOpenMap_coe.preimage_interior_eq_interior_preimage OnePoint.continuous_coe,
      OnePoint.isOpenMap_coe.preimage_interior_eq_interior_preimage OnePoint.continuous_coe] at hh'
    exact hh'
  have hTf (d : κ) (hdp : pole∉V d) :
      ∀ x∈frontier (T d),∃ j∈V d,x∈closedBall (c j) (r j) := by
    intro x hx
    rw [show frontier (T d)=((↑) : ℂ → OnePoint ℂ) ⁻¹' frontier (N '' K d) from trace_frontier _,
      ←N.image_frontier] at hx
    obtain ⟨y,hy,hey⟩:=hx
    obtain ⟨j,hj,u,hu,heu⟩:=mem_iUnion₂.mp (hfront d hy)
    have hjp : j≠pole:=fun h=>hdp (h ▸ hj)
    have hh : (x:OnePoint ℂ)∈N '' ((↑) '' closedBall (z j) (ρ j) : Set (OnePoint ℂ)):=
      ⟨y,⟨u,hu,heu⟩,hey⟩
    rw [hc j hjp] at hh
    obtain ⟨v,hv,hev⟩:=hh
    have hvx : v=x:=OnePoint.coe_injective hev
    exact ⟨j,hj,hvx ▸ hv⟩
  have hTp (d : κ) (hdp : pole∉V d) :
      ∀ i∈V d,∀ j∈V d,dist (c i) (c j)≤r i+r j := by
    intro i hi j hj
    by_cases hij : i=j
    · subst j
      simp only [dist_self]
      exact add_nonneg (hr i) (hr i)
    exact transformed_disks_touch N (hρ i) (hρ j) (hpair d i hi j hj hij)
      (hc i (fun h=>hdp (h ▸ hi))) (hc j (fun h=>hdp (h ▸ hj)))
  obtain ⟨s,hs,hcell,hbud,hbad⟩:=selected_tile_budget V hV pole T hTc hTd c r hr hdisj hTf hTp D hinc
  exact ⟨(fun d=>c (s d)),(fun d=>r (s d)),s,hs,(fun d=>hr (s d)),hcell,hbud,hbad⟩
end CannonTileTopology
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FaceHullCompact ===
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding CannonTileTopology
open scoped OnePoint
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)]
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma faceHull_compact (z : ℂ → ℂ) (d : Faces F) : IsCompact (faceHull F z d) :=
  ((faceVertices F d).finite_toSet.image z).isCompact_convexHull ℝ
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma FacialCycle.hull_regular {d : Faces F} (C : FacialCycle F d) (z : ℂ → ℂ)
    (hpos : 0<area (z C.a) (z C.b) (z C.c)) :
    closure (interior (faceHull F z d))=faceHull F z d := by
  rw [C.hull_eq,convexHull_interior hpos,convexHull_closure_inside hpos]
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma sphereTile_regular (z : ℂ → ℂ) (out d : Faces F)
    (hcycles : ∀ e : Faces F,∃ C : FacialCycle F e,0<area (z C.a) (z C.b) (z C.c)) :
    closure (interior (sphereTile F z out d))=sphereTile F z out d := by
  obtain ⟨C,hC⟩:=hcycles d
  have hc:=faceHull_compact z d
  have hr:=C.hull_regular z hC
  unfold sphereTile
  split_ifs with h
  · subst d
    rw [interior_compl,coe_closure_interior hc hr,closure_compl,coe_image_interior]
  · exact coe_regular hc hr
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma sphereTile_interiors_disjoint (z : ℂ → ℂ) (out : Faces F)
    (hcycles : ∀ e : Faces F,∃ C : FacialCycle F e,0<area (z C.a) (z C.b) (z C.c))
    (hI : ∀ d e : Faces F,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull F z d)) (interior (faceHull F z e)))
    (hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out) :
    Pairwise fun d e=>Disjoint (interior (sphereTile F z out d)) (interior (sphereTile F z out e)) := by
  have ho (d : Faces F) (hd : d≠out) :
      Disjoint (interior (sphereTile F z out d)) (interior (sphereTile F z out out)) := by
    obtain ⟨C,hC⟩:=hcycles out
    have hs : faceHull F z d⊆faceHull F z out := by
      rw [←hfill]
      exact subset_iUnion (fun e : {e : Faces F // e≠out}=>faceHull F z e.val) ⟨d,hd⟩
    simp only [sphereTile,if_neg hd,ite_true,coe_image_interior,interior_compl,
      coe_closure_interior (faceHull_compact z out) (C.hull_regular z hC)]
    apply Set.disjoint_left.mpr
    rintro p ⟨q,hq,rfl⟩ hpo
    exact hpo ⟨q,hs (interior_subset hq),rfl⟩
  intro d e hde
  by_cases hd : d=out
  · subst d
    exact (ho e hde.symm).symm
  by_cases he : e=out
  · subst e
    exact ho d hd
  simp only [sphereTile,if_neg hd,if_neg he,coe_image_interior]
  exact (hI d e hd he hde).image OnePoint.coe_injective.injOn (subset_univ _) (subset_univ _)
omit [DecidableEq ι] [Nonempty ι] [Fintype (Faces F)] in
lemma sphereTile_frontier_disks (z : ℂ → ℂ) (r : ℂ → ℝ)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=r (F i 0)+r (F i 1))
    (hcycles : ∀ e : Faces F,∃ C : FacialCycle F e,0<area (z C.a) (z C.b) (z C.c)) (out d : Faces F) :
    frontier (sphereTile F z out d)⊆⋃ v∈(faceVertices F d : Set ℂ),
      ((↑) : ℂ → OnePoint ℂ) '' closedBall (z v) (r v) := by
  have he : frontier (sphereTile F z out d)=((↑) : ℂ → OnePoint ℂ) '' frontier (faceHull F z d) := by
    obtain ⟨C,hC⟩:=hcycles d
    unfold sphereTile
    split_ifs with h
    · subst d
      rw [frontier_compl,coe_interior_frontier (faceHull_compact z out) (C.hull_regular z hC)]
    · exact coe_frontier (faceHull_compact z d)
  rw [he]
  rintro p ⟨q,hq,rfl⟩
  obtain ⟨C,hC⟩:=hcycles d
  obtain ⟨u,hu,v,hv,huv,hq⟩:=C.frontier_edges z hC hq
  rcases segment_two_closedBalls (C.developed_length hu hv huv z r hlen) hq with h|h
  · exact mem_iUnion₂.mpr ⟨u,hu,⟨q,h,rfl⟩⟩
  · exact mem_iUnion₂.mpr ⟨v,hv,⟨q,h,rfl⟩⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding CannonTileTopology
open scoped OnePoint
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)]
lemma face_incidence_card_le
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q})) (N : ℕ)
    (hdeg : ∀ v : ℂ,Nat.card {i : ι | v∈range (F i)}≤N) (v : ℂ) :
    (Finset.univ.filter (fun d : Faces F=>v∈faceVertices F d)).card≤N := by
  classical
  by_cases hv : Vertex F v
  · obtain ⟨n,hn,e,a,-⟩:=vertexLink_order F hF Q hQ hK hv
    have he : Nat.card (IncidentFaces F v)=Nat.card (IncidentEdges F v):=
      Nat.card_congr (a.symm.trans e)
    let eqv : {d : Faces F // v∈faceVertices F d}≃IncidentFaces F v :=
      { toFun:=fun d=>⟨d.val,((mem_faceVertices F d.val v).mp d.property).2⟩
        invFun:=fun d=>⟨d.val,(mem_faceVertices F d.val v).mpr ⟨hv,d.property⟩⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl }
    have hc : Nat.card {d : Faces F // v∈faceVertices F d}≤N:=
      (Nat.card_congr eqv).trans he ▸ hdeg v
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hc
  · have he : ∀ d : Faces F,v∉faceVertices F d:=fun d hh=>hv ((mem_faceVertices F d v).mp hh).1
    simp [he]
omit [DecidableEq ι] [Fintype (Faces F)] in
lemma packing_center_tile_incidence
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (r : ℂ → ℝ) (hr : ∀ v,0<r v)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=r (F i 0)+r (F i 1))
    (hsep : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v → r u+r v≤dist (z u) (z v))
    (hcycles : ∀ d : Faces F,∃ C : FacialCycle F d,0<area (z C.a) (z C.b) (z C.c))
    (out : Faces F)
    (hI : ∀ d e : Faces F,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull F z d)) (interior (faceHull F z e)))
    (hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out)
    {v : ℂ} (hv : Vertex F v) (d : Faces F)
    (hvd : (z v:OnePoint ℂ)∈sphereTile F z out d) : v∈faceVertices F d := by
  by_contra hn
  obtain ⟨e,heo,hve⟩:=vertex_inner_face (out:=out) hF Q hQ hK hv
  have hpe : (z v:OnePoint ℂ)∈sphereTile F z out e := by
    rw [sphereTile,if_neg heo]
    exact ⟨z v,subset_convexHull ℝ _ ⟨v,hve,rfl⟩,rfl⟩
  have hde : d≠e:=fun h=>hn (h ▸ hve)
  have hf:=(regular_tiles_inter_frontier (sphereTile_regular z out d hcycles)
    (sphereTile_regular z out e hcycles)
    (sphereTile_interiors_disjoint z out hcycles hI hfill hde) hvd hpe).1
  obtain ⟨j,hj,q,hq,he⟩:=mem_iUnion₂.mp (sphereTile_frontier_disks z r hlen hcycles out d hf)
  have hqv : q=z v:=OnePoint.coe_injective he
  subst q
  have hne : v≠j:=fun h=>hn (h ▸ hj)
  have hs:=hsep v hv j ((mem_faceVertices F d j).mp hj).1 hne
  have hd:=mem_closedBall.mp hq
  linarith [hr v]
end CannonEmbeddedArc.Arc
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.PackingNormalizedTileBudget ===
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding CannonTileTopology
open scoped OnePoint BigOperators
open scoped Classical
variable {ι : Type*} [Fintype ι]
variable {F : ι → Arc ℂ} [Fintype (Faces F)]
theorem packing_normalized_tile_budget [DecidableEq ι] [Nonempty ι]
    (hF : Pairwise fun i j=>Compatible (F i) (F j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (F i)⊆⋃p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (F i))\{q}))
    (z : ℂ → ℂ) (ρ : ℂ → ℝ) (hρ : ∀ v,0<ρ v)
    (hlen : ∀ i,dist (z (F i 0)) (z (F i 1))=ρ (F i 0)+ρ (F i 1))
    (hsep : ∀ u,Vertex F u → ∀ v,Vertex F v → u≠v → ρ u+ρ v≤dist (z u) (z v))
    (hcycles : ∀ d : Faces F,∃ C : FacialCycle F d,0<area (z C.a) (z C.b) (z C.c))
    (out : Faces F)
    (hI : ∀ d e : Faces F,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull F z d)) (interior (faceHull F z e)))
    (hfill : (⋃ d : {d : Faces F // d≠out},faceHull F z d.val)=faceHull F z out)
    (pole : ℂ) (hpv : Vertex F pole)
    (N : OnePoint ℂ ≃ₜ OnePoint ℂ) (hN : N∈CannonMobius.biholomorphic) (hpole : N (z pole)=∞)
    (D : ℕ) (hdeg : ∀ v : ℂ,Nat.card {i : ι | v∈range (F i)}≤D) :
    let T : Faces F → Set ℂ:=fun d=>((↑) : ℂ → OnePoint ℂ) ⁻¹' (N '' sphereTile F z out d)
    ∃ c : Faces F → ℂ,∃ r : Faces F → ℝ,∃ s : Faces F → ℂ,
      (∀ d,s d∈faceVertices F d) ∧ (∀ d,0≤r d) ∧
      (∀ d,pole∉faceVertices F d → T d⊆closedBall (c d) (3*r d)) ∧
      (∀ p : ℂ,∀ R : ℝ,0≤R →
        (∑ d,if pole∉faceVertices F d ∧ (T d∩closedBall p R).Nonempty then (min (r d) R)^2 else 0)
          ≤(25*(D:ℝ)+1)*R^2) ∧
      (Finset.univ.filter (fun d=>¬pole∉faceVertices F d)).card≤D := by
  classical
  let ν:=GraphVertices F
  let _ : Fintype ν:=Fintype.ofFinite ν
  let V : Faces F → Finset ν:=fun d=>Finset.univ.filter (fun j=>j.val∈faceVertices F d)
  have hmem (d : Faces F) (j : ν) : j∈V d ↔ j.val∈faceVertices F d:=by simp [V]
  have hV (d : Faces F) : (V d).Nonempty := by
    obtain ⟨C,_⟩:=hcycles d
    have hC : C.a∈faceVertices F d:=by rw [C.vertices]; simp
    exact ⟨⟨C.a,((mem_faceVertices F d C.a).mp hC).1⟩,(hmem _ _).mpr hC⟩
  have hf (d : Faces F) : frontier (sphereTile F z out d)⊆
      ⋃ j∈V d,((↑) '' closedBall (z j.val) (ρ j.val) : Set (OnePoint ℂ)) := by
    intro x hx
    obtain ⟨j,hj,hxj⟩:=mem_iUnion₂.mp (sphereTile_frontier_disks z ρ hlen hcycles out d hx)
    exact mem_iUnion₂.mpr ⟨⟨j,((mem_faceVertices F d j).mp hj).1⟩,(hmem _ _).mpr hj,hxj⟩
  have hp (d : Faces F) (i : ν) (hi : i∈V d) (j : ν) (hj : j∈V d) (hij : i≠j) :
      dist (z i.val) (z j.val)=ρ i.val+ρ j.val := by
    obtain ⟨C,_⟩:=hcycles d
    obtain ⟨k,hk⟩:=C.pair_edge ((hmem _ _).mp hi) ((hmem _ _).mp hj) (Subtype.val_injective.ne hij)
    exact hk.developed_length z ρ (hlen k)
  have hpinc (d : Faces F) (hp : (z pole:OnePoint ℂ)∈sphereTile F z out d) : (⟨pole,hpv⟩ : ν)∈V d :=
    (hmem _ _).mpr (packing_center_tile_incidence hF Q hQ hK z ρ hρ hlen hsep hcycles out hI hfill hpv d hp)
  have hinc (j : ν) : (Finset.univ.filter (fun d : Faces F=>j∈V d)).card≤D := by
    simpa only [hmem] using face_incidence_card_le hF Q hQ hK D hdeg j.val
  obtain ⟨c,r,s,hs,hr,hcell,hbud,hbad⟩:=pole_chart_tile_budget V hV (⟨pole,hpv⟩ : ν)
    (sphereTile F z out) (sphereTile_closed z out)
    (sphereTile_interiors_disjoint z out hcycles hI hfill)
    (fun j=>z j.val) (fun j=>ρ j.val) (fun j=>hρ j.val)
    (fun i j hij=>hsep i.val i.property j.val j.property (Subtype.val_injective.ne hij))
    hf hp hpinc N hN hpole D hinc
  refine ⟨c,r,(fun d=>(s d).val),(fun d=>(hmem _ _).mp (hs d)),hr,?_,?_,?_⟩
  · simpa only [hmem] using hcell
  · simpa only [hmem] using hbud
  · simpa only [hmem] using hbad
end CannonEmbeddedArc.Arc
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.SelectedFaceChargingCounts ===
section
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence
open scoped Classical
variable {X ι : Type*} [MetricSpace X] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {H : ι → Arc ℂ} [Fintype (Faces H)]
lemma selected_face_charging_counts
    (hH : Pairwise fun i j=>Compatible (H i) (H j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (H i) ⊆ ⋃p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (H i))\{q}))
    (D : ℕ) (hdeg : ∀ v : ℂ,Nat.card {i : ι | v∈range (H i)} ≤ D)
    (e : ℂ → X) (sel : Faces H → ℂ) (hsel : ∀ d,sel d∈faceVertices H d)
    (T : Finset X) (mesh L : ℝ) (kr kc : ℕ)
    (hrow : ∀ x : X,(T.filter (fun y=>dist x y<(L+3)*mesh)).card ≤ kr)
    (hcol : ∀ x : X,Nat.card {v : ℂ | Vertex H v ∧ dist (e v) x<(L+3)*mesh} ≤ kc) :
    (∀ d : Faces H,(Finset.univ.filter (fun i : T=>dist i.val (e (sel d))<2*mesh+mesh+L*mesh)).card ≤ kr) ∧
    (∀ i : T,(Finset.univ.filter (fun d : Faces H=>dist i.val (e (sel d))<2*mesh+mesh+L*mesh)).card ≤ D*kc) := by
  classical
  have he : 2*mesh+mesh+L*mesh=(L+3)*mesh:=by ring
  constructor
  · intro d
    apply (Finset.card_le_card_of_injOn (fun i : T=>i.val) (t:=T.filter (fun y=>dist (e (sel d)) y<(L+3)*mesh))
      (by
        intro i hi
        exact Finset.mem_filter.mpr ⟨i.property,by simpa only [he,dist_comm] using (Finset.mem_filter.mp hi).2⟩)
      (fun i _ j _ hij=>Subtype.ext hij)).trans (hrow _)
  · intro i
    let S:=Finset.univ.filter (fun d : Faces H=>dist i.val (e (sel d))<2*mesh+mesh+L*mesh)
    have hImg : (S.image sel).card ≤ kc := by
      have hfin : {v : ℂ | Vertex H v ∧ dist (e v) i.val<(L+3)*mesh}.Finite:=
        (finite_vertex_set H).subset (fun _ h=>h.1)
      have hsub : (S.image sel : Set ℂ) ⊆ {v : ℂ | Vertex H v ∧ dist (e v) i.val<(L+3)*mesh} := by
        rintro v hv
        obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hv
        refine ⟨((mem_faceVertices H d (sel d)).mp (hsel d)).1,?_⟩
        simpa only [he,dist_comm] using (Finset.mem_filter.mp hd).2
      have hh:=Nat.card_mono hfin hsub
      have hh' : (S.image sel).card ≤ Nat.card {v : ℂ | Vertex H v ∧ dist (e v) i.val<(L+3)*mesh}:=by
        simpa [Nat.card_eq_fintype_card] using hh
      exact hh'.trans (hcol _)
    apply (Finset.card_le_mul_card_image S D (f:=sel) ?_).trans (Nat.mul_le_mul_left D hImg)
    intro v hv
    apply (Finset.card_le_card (show S.filter (fun d=>sel d=v) ⊆
      Finset.univ.filter (fun d : Faces H=>v∈faceVertices H d) from ?_)).trans
        (face_incidence_card_le hH Q hQ hK D hdeg v)
    intro d hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [←(Finset.mem_filter.mp hd).2]
    exact hsel d
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding CannonMobius
open CannonCarrierCharging CannonCells CannonUniformization
open scoped OnePoint BigOperators
open scoped Classical
variable {X ι : Type*} [MetricSpace X] [LocallyPathConnectedSpace X]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {H : ι → Arc ℂ} [Fintype (Faces H)]
theorem packing_radial_modulus_bound
    (hH : Pairwise fun i j=>Compatible (H i) (H j))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i,range (H i) ⊆ ⋃p∈Q,segment ℝ p.1 p.2)
    (hK : ∀ q : ℂ,IsPreconnected ((⋃ i,range (H i))\{q}))
    (D : ℕ) (hdeg : ∀ v : ℂ,Nat.card {i : ι | v∈range (H i)} ≤ D)
    (e : ℂ → X) (he : Continuous e)
    (z : ℂ → ℂ) (ρ : ℂ → ℝ) (hρ : ∀ v,0<ρ v)
    (hlen : ∀ i,dist (z (H i 0)) (z (H i 1))=ρ (H i 0)+ρ (H i 1))
    (hsep : ∀ u,Vertex H u → ∀ v,Vertex H v → u≠v → ρ u+ρ v ≤ dist (z u) (z v))
    (hcycles : ∀ d : Faces H,∃ C : FacialCycle H d,0<area (z C.a) (z C.b) (z C.c))
    (out : Faces H)
    (hI : ∀ d e : Faces H,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull H z d)) (interior (faceHull H z e)))
    (hfill : (⋃ d : {d : Faces H // d≠out},faceHull H z d.val)=faceHull H z out)
    (pole : ℂ) (hpv : Vertex H pole)
    (N : Sphere ≃ₜ Sphere) (hN : N∈biholomorphic) (hpole : N (z pole)=∞)
    (T : Finset X) (mesh L : ℝ) (hm : 0 < mesh)
    (hcover : ∀ x : X,∃ y∈T,dist x y ≤ mesh)
    (hdiam : ∀ d,∀ x∈compactifiedFace H e d,∀ y∈compactifiedFace H e d,dist x y ≤ L*mesh)
    (kr kc : ℕ)
    (hrow : ∀ x : X,(T.filter (fun y=>dist x y<(L+3)*mesh)).card ≤ kr)
    (hcol : ∀ x : X,Nat.card {v : ℂ | Vertex H v ∧ dist (e v) x<(L+3)*mesh} ≤ kc)
    (hc : ∀ S : Set Sphere,IsPreconnected S →
      IsPreconnected (⋃(d : {d : Faces H // (S∩sphereTile H z out d).Nonempty}),compactifiedFace H e d.val))
    (F : Set (Set X)) (hFn : ∀ E∈F,E.Nonempty)
    (p : ℂ) (a b R : ℝ) (hab : a ≤ b) (hb : b ≤ R) (hR : 0 ≤ R)
    (hcross : ∀ t∈Icc a b,
      ∃ x∈⋃(d : {d : Faces H // (((↑) '' sphere p t : Set Sphere)∩N '' sphereTile H z out d).Nonempty}),compactifiedFace H e d.val,
      ∃ y∈⋃(d : {d : Faces H // (((↑) '' sphere p t : Set Sphere)∩N '' sphereTile H z out d).Nonempty}),compactifiedFace H e d.val,
        ∀ γ : Path x y,range γ∈F) :
    (b-a)^2 ≤ 36*(26*(D:ℝ)+1)*R^2*(kr:ℝ)*(D*kc:ℕ)*
      modulus (fun i : T=>ball i.val (2*mesh)) F := by
  classical
  obtain ⟨c,rad,sel,hsel,hrad,hcell,hbudget,hbad⟩:=packing_normalized_tile_budget
    hH Q hQ hK z ρ hρ hlen hsep hcycles out hI hfill pole hpv N hN hpole D hdeg
  obtain ⟨hrow',hcol'⟩:=selected_face_charging_counts hH Q hQ hK D hdeg e sel hsel T mesh L kr kc hrow hcol
  have hconn : ∀ t∈Icc a b,IsPreconnected
      (⋃(d : {d : Faces H // (((↑) '' sphere p t : Set Sphere)∩N '' sphereTile H z out d).Nonempty}),compactifiedFace H e d.val) := by
    intro t _
    exact spherical_circle_carriers_preconnected (compactifiedFace H e) (fun d=>N '' sphereTile H z out d)
      (normalized_carrier (compactifiedFace H e) (sphereTile H z out) hc N) p t
  exact clipped_spherical_carrier_modulus (compactifiedFace H e) (fun d=>N '' sphereTile H z out d)
    (fun d=>e (sel d)) (fun i : T=>i.val) mesh mesh (L*mesh) hm
    (fun d x hx=>hdiam d x hx (e (sel d)) (compactifiedFace_vertex e he (hsel d))) F hFn
    (by
      intro x
      obtain ⟨y,hy,hxy⟩:=hcover x
      refine ⟨⟨y,hy⟩,?_⟩
      change dist x y<2*mesh
      linarith)
    c rad (fun d=>pole∉faceVertices H d) hrad p hab hb hR D hcell (by
      refine le_trans (Finset.sum_le_sum (fun d _=>?_)) (hbudget p R hR)
      by_cases hd : pole∉faceVertices H d ∧ (((↑) : ℂ → Sphere) ⁻¹' (N '' sphereTile H z out d)∩closedBall p R).Nonempty <;> simp only [hd,ite_false,le_refl])
    (by
      convert hbad using 1
      congr 1
      ext d
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]) hconn hcross kr (D*kc) hrow' hcol'
end CannonEmbeddedArc.Arc
end
end
section
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set Metric Topology CannonFaceIncidence CannonTriangleWinding CannonMobius
open CannonCarrierCharging CannonCells CannonUniformization
open scoped OnePoint BigOperators
open scoped Classical
variable {X : Type*} [MetricSpace X] [LocallyPathConnectedSpace X]
theorem packing_relative_modulus_cost
    (LI σ : ℝ)
    (hinner : ∀ o u v : X,∀ s : ℝ,0<s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn (closedBall o (LI*s)) u v)
    (houter : ∀ o u v : X,∀ s : ℝ,0<s → s ≤ dist o u → s ≤ dist o v →
      JoinedIn (ball o (σ*s))ᶜ u v) :
    ∃ V : ℝ → ℝ,(∀ ε,0<ε → 0<V ε) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    ∀ (H : ι → Arc ℂ) [Fintype (Faces H)],
    Pairwise (fun i j=>Compatible (H i) (H j)) →
    ∀ (Q : Finset (ℂ × ℂ)),(∀ i,range (H i) ⊆ ⋃p∈Q,segment ℝ p.1 p.2) →
    (∀ q : ℂ,IsPreconnected ((⋃ i,range (H i))\{q})) →
    ∀ (D : ℕ),(∀ v : ℂ,Nat.card {i : ι | v∈range (H i)} ≤ D) →
    ∀ (e : ℂ → X),Continuous e →
    ∀ (z : ℂ → ℂ) (ρ : ℂ → ℝ),(∀ v,0<ρ v) →
    (∀ i,dist (z (H i 0)) (z (H i 1))=ρ (H i 0)+ρ (H i 1)) →
    (∀ u,Vertex H u → ∀ v,Vertex H v → u≠v → ρ u+ρ v ≤ dist (z u) (z v)) →
    (∀ d : Faces H,∃ C : FacialCycle H d,0<area (z C.a) (z C.b) (z C.c)) →
    ∀ (out : Faces H),
    (∀ d e : Faces H,d≠out → e≠out → d≠e →
      Disjoint (interior (faceHull H z d)) (interior (faceHull H z e))) →
    ((⋃ d : {d : Faces H // d≠out},faceHull H z d.val)=faceHull H z out) →
    ∀ (N : Sphere ≃ₜ Sphere),N∈biholomorphic →
    ∀ (T : Finset X) (mesh L : ℝ),0 < mesh →
    (∀ x : X,∃ y∈T,dist x y ≤ mesh) →
    (∀ d,∀ x∈compactifiedFace H e d,∀ y∈compactifiedFace H e d,dist x y ≤ L*mesh) →
    ∀ (kr kc : ℕ),
    (∀ x : X,(T.filter (fun y=>dist x y<(L+3)*mesh)).card ≤ kr) →
    (∀ x : X,Nat.card {v : ℂ | Vertex H v ∧ dist (e v) x<(L+3)*mesh} ≤ kc) →
    (∀ S : Set Sphere,IsPreconnected S →
      IsPreconnected (⋃(d : {d : Faces H // (S∩sphereTile H z out d).Nonempty}),compactifiedFace H e d.val)) →
    ∀ (g : C(X,Sphere)),
    (∀ S : Set Sphere,g ⁻¹' S ⊆
      ⋃(d : {d : Faces H // (S∩N '' sphereTile H z out d).Nonempty}),compactifiedFace H e d.val) →
    ∀ (v : Fin 3 → ℂ) (s : ℝ),0<s → (∀ i,Vertex H (v i)) →
      (∀ i j,i≠j → s ≤ dist (e (v i)) (e (v j))) →
      (∀ i,g (e (v i))=std i) → (∀ i,N (z (v i))=std i) →
    ∀ (o a₀ b₀ : X) (r R ε : ℝ),0<r → 0<R → R ≤ s/2 →
      dist o a₀ ≤ r → R ≤ dist o b₀ →
      0<dist (g o) (g b₀) → 0<ε →
      ε*dist (g o) (g b₀)<dist (g o) (g a₀) →
    V ε ≤ 324*(26*(D:ℝ)+1)*(kr:ℝ)*(D*kc:ℕ)*
      modulus (fun i : T=>ball i.val (2*mesh)) (annulusFamily o (LI*r) (σ*R)) := by
  obtain ⟨C,hC,hwit⟩:=relative_radial_carrier_witness
  have hCp : 0<C:=by linarith
  let η : ℝ → ℝ:=fun ε=>min 1 (ε^2/(204*C^2))
  have hηp (ε : ℝ) (hε : 0<ε) : 0<η ε:=by dsimp [η]; positivity
  refine ⟨fun ε=>(η ε)^2,fun ε hε=>sq_pos_of_pos (hηp ε hε),?_⟩
  intro ι _ _ _ H _ hH Q hQ hK D hdeg e he z ρ hρ hlen hsep hcycles out hI hfill N hN
    T mesh L hm hcover hdiam kr kc hrow hcol hc g hpre v s hs hv hvs hmark hNm
    o a₀ b₀ r R ε hr hR hRs ha₀ hb₀ hdb hε hdiff
  have hη1 : η ε ≤ 1:=min_le_left _ _
  have hηε : 102*η ε*C^2<ε^2 := by
    have hh : η ε*(204*C^2) ≤ ε^2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right 1 (ε^2/(204*C^2)))
    nlinarith [sq_pos_of_pos hε]
  obtain ⟨i,p,a,b,ha,hab,hb,hw,hcross⟩:=hwit LI σ hinner houter
    (compactifiedFace H e) (fun d=>N '' sphereTile H z out d) g hpre
    (fun i=>e (v i)) s hs hvs hmark o a₀ b₀ r R ε (η ε) hr hR hRs ha₀ hb₀ hdb hε
    (hηp ε hε).le hη1 hηε hdiff
  let NN : Sphere ≃ₜ Sphere:=N.trans (markedChart i)
  have hNN : NN∈biholomorphic := by
    change markedChart i*N∈biholomorphic
    exact biholomorphic.mul_mem (markedChart_biholomorphic i) hN
  have hNp : NN (z (v i))=∞ := by
    change markedChart i (N (z (v i)))=∞
    rw [hNm,markedChart_pole]
  let S:=C*dist (g o) (g b₀)
  have hS : 0<S:=mul_pos hCp hdb
  have hcross' : ∀ t∈Icc a b,
      ∃ x∈⋃(d : {d : Faces H // (((↑) '' sphere p t : Set Sphere)∩NN '' sphereTile H z out d).Nonempty}),compactifiedFace H e d.val,
      ∃ y∈⋃(d : {d : Faces H // (((↑) '' sphere p t : Set Sphere)∩NN '' sphereTile H z out d).Nonempty}),compactifiedFace H e d.val,
        ∀ γ : Path x y,range γ∈annulusFamily o (LI*r) (σ*R) := by
    have heq (d : Faces H) : NN '' sphereTile H z out d=markedChart i '' (N '' sphereTile H z out d) := by
      rw [image_image]
      rfl
    intro t ht
    obtain ⟨x,hx,y,hy,hpaths⟩:=hcross t ht
    have hmem (x : X)
        (hx : x∈⋃(d : {d : Faces H // (((↑) '' sphere p t : Set Sphere)∩markedChart i '' (N '' sphereTile H z out d)).Nonempty}),compactifiedFace H e d.val) :
        x∈⋃(d : {d : Faces H // (((↑) '' sphere p t : Set Sphere)∩NN '' sphereTile H z out d).Nonempty}),compactifiedFace H e d.val := by
      obtain ⟨d,hd⟩:=mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨⟨d.val,?_⟩,hd⟩
      rw [heq]
      exact d.property
    exact ⟨x,hmem x hx,y,hmem y hy,hpaths⟩
  have hbound:=packing_radial_modulus_bound hH Q hQ hK D hdeg e he z ρ hρ hlen hsep hcycles
    out hI hfill (v i) (hv i) NN hNN hNp T mesh L hm hcover hdiam kr kc hrow hcol hc
    (annulusFamily o (LI*r) (σ*R))
    (fun E hE=>by
      obtain ⟨x,y,γ,hγ,hrest⟩:=hE
      subst E
      exact ⟨x,0,γ.source⟩)
    p a b (3*S) hab hb (by positivity) hcross'
  have hh : S^2*(η ε)^2 ≤ S^2*(324*(26*(D:ℝ)+1)*(kr:ℝ)*(D*kc:ℕ)*
      modulus (fun i : T=>ball i.val (2*mesh)) (annulusFamily o (LI*r) (σ*R))) := by
    calc S^2*(η ε)^2 = (b-a)^2 := by rw [hw]; dsimp [S]; ring
         _ ≤ _ := hbound
         _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hS)).mp (by simpa only [mul_comm] using hh)
end CannonEmbeddedArc.Arc
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryPackingRelativeTests ===
section
section
noncomputable section
namespace CannonRelease
open Set Metric Topology CannonGraph CannonVisual CannonMobius CannonCells CannonUniformization
open CannonEmbeddedArc CannonEmbeddedArc.Arc CannonFaceIncidence CannonFiniteNormalization
open CannonCarrierCharging
open scoped OnePoint
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_packing_relative_tests (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ L LI σ s r₀ Z : ℝ,1 ≤ L ∧ 1 ≤ LI ∧ 0<σ ∧ σ ≤ 1 ∧ 0<s ∧ 0<r₀ ∧ 0 ≤ Z ∧
    ∃ V : ℝ → ℝ,(∀ ε,0<ε → 0<V ε) ∧
    ∀ mesh : ℝ,0 < mesh → mesh ≤ r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T,∀ y∈T,x≠y → mesh ≤ dist x y) →
      (∀ x : Boundary D,∃ y∈T,dist x y ≤ mesh) →
    ∃ g : C(Boundary D,Sphere),Function.Surjective g ∧
      (∀ x y,g x=g y → dist x y ≤ 2*(L*mesh)) ∧
      ∀ (o a b : Boundary D) (r R ε : ℝ),0<r → 0<R → R ≤ s →
        dist o a ≤ r → R ≤ dist o b → 0<dist (g o) (g b) → 0<ε →
        ε*dist (g o) (g b)<dist (g o) (g a) →
      V ε ≤ Z*modulus (fun i : T=>ball i.val (2*mesh)) (annulusFamily o (LI*r) (σ*R)) := by
  classical
  let _ := visualMetricSpace D hδ
  let _ : LocallyPathConnectedSpace SphereTwo:=CannonPaths.sphere_locallyPathConnected
  let _ : LocallyPathConnectedSpace (Boundary D):=φ.symm.isQuotientMap.locallyPathConnectedSpace
  dsimp only
  obtain ⟨M,L,r₀,hM,hL,hr₀,N,c,hc,hc1,kr,kc,hprod⟩:=boundary_finite_sphere_realizations D hδ φ
  obtain ⟨LI,hLI,hi⟩:=boundary_controlled_paths D hδ φ
  obtain ⟨σ,hσ,hσ1,ho⟩:=boundary_outside_paths D hδ φ
  have hinner : ∀ o u v : Boundary D,∀ r : ℝ,0<r → dist o u ≤ r → dist o v ≤ r →
      JoinedIn (closedBall o (LI*r)) u v := by
    intro o u v r hr hu hv
    exact (hi o u v r hr hu hv).mono (fun x hx=>by
      change dist o x<LI*r at hx
      rw [mem_closedBall,dist_comm]
      exact hx.le)
  have houter : ∀ o u v : Boundary D,∀ r : ℝ,0<r → r ≤ dist o u → r ≤ dist o v →
      JoinedIn (ball o (σ*r))ᶜ u v := by
    intro o u v r hr hu hv
    exact (ho o u v r hr hu hv).mono (fun x hx=>by
      change σ*r<dist o x at hx
      rw [mem_compl_iff,mem_ball,dist_comm]
      exact not_lt.mpr hx.le)
  obtain ⟨V,hV,hcost⟩:=packing_relative_modulus_cost LI σ hinner houter
  let marks : Fin 3 → Boundary D:=fun i=>φ.symm (roundChart (std i))
  have hmarks : Function.Injective marks:=φ.symm.injective.comp (roundChart.injective.comp std_injective)
  obtain ⟨sep,hsep,hsepmarks⟩:=three_separation marks hmarks
  have hMp : 0<1+M:=by linarith
  let small:=min r₀ (sep/(8*(1+M)))
  have hsmall : 0<small:=lt_min hr₀ (div_pos hsep (by positivity))
  let Z : ℝ:=324*(26*(N:ℝ)+1)*(kr:ℝ)*(N*kc:ℕ)
  refine ⟨L,LI,σ,sep/4,small,Z,hL,hLI,hσ,hσ1,by positivity,hsmall,by dsimp [Z]; positivity,V,hV,?_⟩
  intro mesh hm hms T hTsep hcover
  have hmesh₀ : mesh ≤ r₀:=hms.trans (min_le_left _ _)
  have hsmallmesh : (1+M)*mesh ≤ sep/8 := by
    have hh:=(le_div_iff₀ (show 0<8*(1+M) by positivity)).mp (hms.trans (min_le_right _ _))
    nlinarith
  let : Infinite (Boundary D):=Infinite.of_injective
    (fun z : ℂ=>φ.symm (roundChart (z:Sphere)))
    (φ.symm.injective.comp (roundChart.injective.comp OnePoint.coe_injective))
  obtain ⟨p,hp⟩:=T.exists_notMem
  obtain ⟨e,he,heR,ι,hι,hιd,hιn,H,hH,Q,hQ,hT,hK,hE,hD,hdiam,hN,hrow,hcol,hdeg,htri,hfaces,
    out,hout,B,z,hz,hlen,hdis,hring,hull,J,hJ,hJI,f,hfs,hfin,hfout,hfedge,hfiber,hconn,hpre,hnorm⟩:=
    hprod mesh hm hmesh₀ T hTsep hcover p hp
  let _ : Fintype ι:=hι
  let _ : DecidableEq ι:=hιd
  let _ : Nonempty ι:=hιn
  let _ : Fintype (Faces H):=hfaces
  obtain ⟨v,hv,hva,Norm,hNorm,g,hg,hgs,hmark,rest⟩:=packing_center_normalized_realization
    H e T mesh M sep marks hT hcover hE hsepmarks (by linarith) z B.radius
    (fun v _=>B.radius_pos v) hdis f hfs hfedge
  have hmarksep : ∀ i j,i≠j → sep/2 ≤ dist (e (v i).val) (e (v j).val) := by
    intro i j hij
    have hs:=hsepmarks i j hij
    have h1:=hva i
    have h2:=hva j
    have ht:=dist_triangle (marks i) (e (v i).val) (marks j)
    have ht':=dist_triangle (e (v i).val) (e (v j).val) (marks j)
    rw [dist_comm (e (v j).val) (marks j)] at ht'
    linarith
  have hNm (i : Fin 3) : Norm (z (v i).val)=std i := by
    rw [←realization_at_vertex H e z f hfedge (v i),←hg]
    exact hmark i
  have hpre' : ∀ S : Set Sphere,g ⁻¹' S ⊆
      ⋃(d : {d : Faces H // (S∩Norm '' sphereTile H z out d).Nonempty}),compactifiedFace H e d.val := by
    intro S x hx
    have hh:=preimage_carrier_postcompose (compactifiedFace H e) (sphereTile H z out) f Norm hpre S
    apply hh
    change Norm (f x)∈S
    rw [←hg]
    exact hx
  obtain ⟨hcycles,hinter,hfill⟩:=B.hull_geometry hH Q hQ hK htri z hz
  refine ⟨g,hgs,?_,?_⟩
  · intro x y hxy
    exact hfiber x y (Norm.injective (by simpa only [hg] using hxy))
  · intro o a b r R ε hr hR hRs ha hb hgb hε hdiff
    exact hcost H hH Q hQ hK N hdeg e he.continuous z B.radius B.radius_pos hlen hdis hcycles
      out hinter hfill Norm hNorm T mesh L hm hcover hdiam kr kc hrow hcol hconn g hpre'
      (fun i=>(v i).val) (sep/2) (by positivity) (fun i=>(v i).property) hmarksep hmark hNm
      o a b r R ε hr hR (by linarith) ha hb hgb hε hdiff
end CannonRelease
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.Clip ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
namespace CannonAnnular
theorem weighted_open_interval_cover {ι : Type*} [Fintype ι]
    (L U w : ι → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hLU : ∀ i, L i ≤ U i) (hw : ∀ i, 0 ≤ w i)
    (hcover : ∀ t ∈ Ioo a b,
      c ≤ ∑ i, (Icc (L i) (U i)).indicator (fun _ : ℝ => w i) t) :
    c * (b - a) ≤ ∑ i, w i * (U i - L i) := by
  have hint (l u v : ℝ) : Integrable ((Icc l u).indicator (fun _ : ℝ => v)) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hinta : Integrable ((Ioo a b).indicator (fun _ : ℝ => c)) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hle : (Ioo a b).indicator (fun _ : ℝ => c) ≤
      fun t => ∑ i, (Icc (L i) (U i)).indicator (fun _ : ℝ => w i) t := by
    intro t
    by_cases ht : t ∈ Ioo a b
    · simpa [Set.indicator_of_mem ht] using hcover t ht
    · rw [Set.indicator_of_notMem ht]
      exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => hw i) _)
  have hi := integral_mono hinta
    (integrable_finsetSum _ (fun i _ => hint (L i) (U i) (w i))) hle
  rw [integral_finsetSum _ (fun i _ => hint (L i) (U i) (w i))] at hi
  simpa only [integral_indicator_const _ measurableSet_Ioo,
    integral_indicator_const _ measurableSet_Icc, Measure.real,
    Real.volume_Ioo, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hLU _)), smul_eq_mul, mul_comm] using hi
theorem interval_energy_cover {ι : Type*} [Fintype ι]
    (L U w : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hLU : ∀ i, L i ≤ U i) (hw : ∀ i, 0 ≤ w i)
    (hcover : ∀ t ∈ Ioo a b,
      1 ≤ ∑ i, (Icc (L i) (U i)).indicator (fun _ : ℝ => w i) t) :
    (b - a)^2 ≤ (∑ i, (w i)^2) * (∑ i, (U i - L i)^2) := by
  have h := weighted_open_interval_cover L U w a b 1 hab hLU hw hcover
  simp only [one_mul] at h
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hab) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => U i - L i))
theorem overlap_energy {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (R : α → Finset β) (w : β → ℝ) (kr kc : ℕ)
    (hrow : ∀ i, (R i).card ≤ kr)
    (hcol : ∀ j, (Finset.univ.filter (fun i => j ∈ R i)).card ≤ kc) :
    (∑ i, (∑ j ∈ R i, w j)^2) ≤
      (kr : ℝ) * kc * (∑ j, (w j)^2) := by
  classical
  have hrowE (i : α) : (∑ j ∈ R i, w j)^2 ≤ (kr : ℝ) * (∑ j ∈ R i, (w j)^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (R i) (fun _ => (1:ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrow i)
      (Finset.sum_nonneg (fun j _ => sq_nonneg (w j))))
  have hswap : (∑ i, ∑ j ∈ R i, (w j)^2) =
      ∑ j, ((Finset.univ.filter (fun i => j ∈ R i)).card : ℝ) * (w j)^2 := by
    calc
      _ = ∑ i, ∑ j : β, if j ∈ R i then (w j)^2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simp
      _ = ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j ∈ R i), (w j)^2 := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = _ := by simp
  calc
    _ ≤ ∑ i, (kr : ℝ) * (∑ j ∈ R i, (w j)^2) := Finset.sum_le_sum (fun i _ => hrowE i)
    _ = (kr : ℝ) * (∑ i, ∑ j ∈ R i, (w j)^2) := (Finset.mul_sum ..).symm
    _ = (kr : ℝ) * (∑ j, ((Finset.univ.filter (fun i => j ∈ R i)).card : ℝ) * (w j)^2) := by rw [hswap]
    _ ≤ (kr : ℝ) * (∑ j, (kc : ℝ) * (w j)^2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcol j) (sq_nonneg (w j)))
    _ = _ := by rw [← Finset.mul_sum]; ring
theorem annular_energy_transfer {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (R : α → Finset β) (S : α → Finset γ) (ω : β → ℝ) (ρ : γ → ℝ)
    (L U : α → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hω : ∀ j, 0 ≤ ω j) (_hρ : ∀ j, 0 ≤ ρ j) (hLU : ∀ i, L i ≤ U i)
    (hlocal : ∀ i, U i - L i ≤ ∑ j ∈ S i, ρ j)
    (kr kc lr lc : ℕ)
    (hRrow : ∀ i, (R i).card ≤ kr)
    (hRcol : ∀ j, (Finset.univ.filter (fun i => j ∈ R i)).card ≤ kc)
    (hSrow : ∀ i, (S i).card ≤ lr)
    (hScol : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ lc)
    (hcover : ∀ t ∈ Ioo a b,
      1 ≤ ∑ i, (Icc (L i) (U i)).indicator (fun _ : ℝ => ∑ j ∈ R i, ω j) t) :
    (b-a)^2 ≤ ((kr:ℝ)*kc*lr*lc) * (∑ j, (ω j)^2) * (∑ j, (ρ j)^2) := by
  have henergy := interval_energy_cover L U (fun i => ∑ j ∈ R i, ω j) a b hab hLU
    (fun i => Finset.sum_nonneg (fun j _ => hω j)) hcover
  have hωE := overlap_energy R ω kr kc hRrow hRcol
  have hρE : (∑ i, (U i-L i)^2) ≤ (lr:ℝ)*lc*(∑ j, (ρ j)^2) := by
    apply le_trans _ (overlap_energy S ρ lr lc hSrow hScol)
    exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (sub_nonneg.mpr (hLU i)) (hlocal i) 2)
  have hmul := mul_le_mul hωE hρE
    (Finset.sum_nonneg (fun i _ => sq_nonneg (U i-L i))) (by positivity)
  calc
    _ ≤ ((kr:ℝ)*kc*(∑ j, (ω j)^2)) * ((lr:ℝ)*lc*(∑ j, (ρ j)^2)) := henergy.trans hmul
    _ = _ := by ring
end CannonAnnular
namespace CannonAnnular
theorem finite_charge_cover {α β : Type*} [Fintype α] [Fintype β]
    (A : Finset α) (B : Finset β) (R : α → Finset β) (w : β → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hcharge : ∀ j ∈ B, ∃ i ∈ A, j ∈ R i) :
    (∑ j ∈ B, w j) ≤ ∑ i ∈ A, ∑ j ∈ R i, w j := by
  classical
  calc
    _ ≤ ∑ j ∈ B, ∑ i ∈ A, if j ∈ R i then w j else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨i, hi, hij⟩ := hcharge j hj
      have hh := Finset.single_le_sum (s := A) (f := fun i => if j ∈ R i then w j else 0)
        (fun i _ => by split_ifs; exact hw j; exact le_rfl) hi
      simpa only [if_pos hij] using hh
    _ = ∑ i ∈ A, ∑ j ∈ B, if j ∈ R i then w j else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact (Finset.mem_filter.mp hj).2
      · exact fun j _ _ => hw j
theorem interval_cover_of_charging {α β : Type*} [Fintype α] [Fintype β]
    (R : α → Finset β) (w : β → ℝ) (L U : α → ℝ)
    (hw : ∀ j, 0 ≤ w j) (t : ℝ) (B : Finset β)
    (hB : 1 ≤ ∑ j ∈ B, w j)
    (hcharge : ∀ j ∈ B, ∃ i, t ∈ Icc (L i) (U i) ∧ j ∈ R i) :
    1 ≤ ∑ i, (Icc (L i) (U i)).indicator (fun _ : ℝ => ∑ j ∈ R i, w j) t := by
  classical
  let A := Finset.univ.filter (fun i => t ∈ Icc (L i) (U i))
  have hh := finite_charge_cover A B R w hw (by
    intro j hj
    obtain ⟨i, hit, hij⟩ := hcharge j hj
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩, hij⟩)
  apply hB.trans (hh.trans_eq _)
  simp only [A, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t ∈ Icc (L i) (U i) <;> simp [hi]
end CannonAnnular
namespace CannonAnnular
theorem annular_net_charge {X Y α : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (q : α → X) (h : X → Y) (f : X → ℝ) (L U : α → ℝ)
    (x y z : X) (ξ : Y) (R r C t : ℝ)
    (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 2) (hC : 0 ≤ C)
    (hy : R ≤ dist y x ∧ dist y x ≤ 2*R)
    (hnet : ∃ i, dist (q i) y ≤ r)
    (hzoom : ∀ u v, dist u x ≤ 3*R → dist v x ≤ 3*R →
      dist (h u) (h v) ≤ C / R * dist u v)
    (hξ : dist ξ (h y) ≤ 2 * (r / R))
    (hz : dist z y ≤ r / 4) (hf : f z = t)
    (hrange : ∀ i z, dist z (q i) ≤ 2*r → f z ∈ Icc (L i) (U i)) :
    ∃ i, R/2 ≤ dist (q i) x ∧ dist (q i) x ≤ 3*R ∧
      t ∈ Icc (L i) (U i) ∧ dist ξ (h (q i)) ≤ (C+2)*(r/R) := by
  obtain ⟨i, hi⟩ := hnet
  have hqu : dist (q i) x ≤ 3*R := (dist_triangle (q i) y x).trans (by linarith [hy.2])
  have hql : R/2 ≤ dist (q i) x := by
    have hh := dist_triangle y (q i) x
    rw [dist_comm y (q i)] at hh
    linarith [hy.1]
  refine ⟨i, hql, hqu, ?_, ?_⟩
  · rw [← hf]
    apply hrange
    have hh := dist_triangle z y (q i)
    rw [dist_comm y (q i)] at hh
    linarith
  · have hqy : dist (h (q i)) (h y) ≤ C/R*r := by
      exact (hzoom _ _ hqu (by linarith [hy.2])).trans
        (mul_le_mul_of_nonneg_left hi (div_nonneg hC hR.le))
    have hh := dist_triangle ξ (h y) (h (q i))
    rw [dist_comm (h y) (h (q i))] at hh
    calc
      _ ≤ 2*(r/R) + C/R*r := hh.trans (add_le_add hξ hqy)
      _ = _ := by ring
theorem charged_center_in_annulus {X : Type*} [PseudoMetricSpace X]
    (x q p : X) (R d : ℝ) (hR : 0 ≤ R)
    (hq : R/2 ≤ dist q x ∧ dist q x ≤ 3*R)
    (hpq : dist p q ≤ d) (hd : d ≤ R/4) :
    R/4 ≤ dist p x ∧ dist p x ≤ 4*R := by
  constructor
  · have hh := dist_triangle q p x
    rw [dist_comm q p] at hh
    linarith [hq.1]
  · have hh := dist_triangle p q x
    linarith [hq.2]
end CannonAnnular
end
namespace CannonCapacity
open Finset Set
open scoped Classical
theorem bin_interval_detection {ι β : Type*} [Fintype ι] [Fintype β]
    (near : β → ι → Prop) (L U v t : ι → ℝ) (a b B : ℝ)
    (hab : a < b) (hLU : ∀ i, L i ≤ U i) (hv : ∀ i, 0 ≤ v i)
    (hlen : ∀ i, U i-L i = (b-a)*t i)
    (hmult : ∀ i, ((univ.filter (fun z : β => near z i)).card : ℝ) ≤ B)
    (hcover : ∀ z s, s ∈ Ioo a b →
      1 ≤ ∑ i, (Icc (L i) (U i)).indicator (fun _ : ℝ => if near z i then v i else 0) s) :
    (Fintype.card β : ℝ) ≤ B * ∑ i, v i*t i := by
  classical
  have ht : ∀ i, 0 ≤ t i := by
    intro i
    have := sub_nonneg.mpr (hLU i)
    rw [hlen] at this
    exact nonneg_of_mul_nonneg_right this (sub_pos.mpr hab)
  have hb (z : β) := CannonAnnular.weighted_open_interval_cover L U
    (fun i => if near z i then v i else 0) a b 1 hab.le hLU
    (fun i => by split_ifs; exact hv i; exact le_rfl) (hcover z)
  have hh := Finset.sum_le_sum (s := univ) (fun z _ => hb z)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul] at hh
  have hr : ∑ z : β, ∑ i : ι, (if near z i then v i else 0)*(U i-L i) ≤
      (b-a)*(B * ∑ i, v i*t i) := by
    rw [sum_comm]
    calc
      _ = ∑ i : ι, ((univ.filter (fun z : β => near z i)).card : ℝ)*v i*((b-a)*t i) := by
        apply sum_congr rfl
        intro i _
        rw [← sum_mul,hlen,← sum_filter]
        simp
      _ ≤ ∑ i : ι, B*v i*((b-a)*t i) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hmult i) (hv i)) (mul_nonneg (sub_pos.mpr hab).le (ht i))
      _ = _ := by simp_rw [show ∀ i, B*v i*((b-a)*t i) = (b-a)*B*(v i*t i) by intro i; ring]
                  rw [← mul_sum]; ring
  have hfinal := hh.trans hr
  rw [mul_comm (Fintype.card β : ℝ)] at hfinal
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp hfinal
theorem mixed_capacity_of_detection {ι : Type*} [Fintype ι]
    (t σ : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hσ : ∀ i, 0 ≤ σ i)
    {L Q C B E bins : ℝ} (hL : 0 < L) (hQ : 0 < Q) (_hC : 0 ≤ C)
    (hB : 0 < B) (hE : 0 ≤ E) (hb : 0 ≤ bins)
    (henergy : ∑ i, (σ i)^2 ≤ E)
    (hlarge : 2*B*C ≤ L*bins)
    (hsmall : 4*B^2*E*C < Q*bins^2)
    (hdetect : bins ≤ B * ∑ i, (if L ≤ Q*t i then 1 else σ i)*t i) :
    C ≤ ∑ i, min (L*t i) (Q*(t i)^2) := by
  classical
  let large := univ.filter (fun i => L ≤ Q*t i)
  let small := univ.filter (fun i => ¬ L ≤ Q*t i)
  have hnon : ∀ i, 0 ≤ min (L*t i) (Q*(t i)^2) :=
    fun i => le_min (mul_nonneg hL.le (ht i)) (mul_nonneg hQ.le (sq_nonneg _))
  by_contra hn
  have hcap : ∑ i, min (L*t i) (Q*(t i)^2) < C := lt_of_not_ge hn
  have hla : L * (∑ i ∈ large, t i) ≤ C := by
    calc
      _ = ∑ i ∈ large, min (L*t i) (Q*(t i)^2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have hh := (mem_filter.mp hi).2
        rw [min_eq_left (by nlinarith [mul_le_mul_of_nonneg_right hh (ht i)])]
      _ ≤ ∑ i, min (L*t i) (Q*(t i)^2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hnon i)
      _ ≤ C := hcap.le
  have hsm : Q * (∑ i ∈ small, (t i)^2) ≤ C := by
    calc
      _ = ∑ i ∈ small, min (L*t i) (Q*(t i)^2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have hh := le_of_not_ge (mem_filter.mp hi).2
        rw [min_eq_right (by nlinarith [mul_le_mul_of_nonneg_right hh (ht i)])]
      _ ≤ ∑ i, min (L*t i) (Q*(t i)^2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hnon i)
      _ ≤ C := hcap.le
  have hde : bins ≤ B*((∑ i ∈ large, t i) + ∑ i ∈ small, σ i*t i) := by
    convert hdetect using 1
    congr 1
    simp only [large,small,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp_all
  have hmass : bins ≤ 2*B*(∑ i ∈ small, σ i*t i) := by
    nlinarith
  have hCS := sum_mul_sq_le_sq_mul_sq small σ t
  have hsumσ : ∑ i ∈ small, (σ i)^2 ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)).trans henergy
  have hsmt : 0 ≤ ∑ i ∈ small, (t i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hsms : 0 ≤ ∑ i ∈ small, σ i*t i := sum_nonneg (fun i _ => mul_nonneg (hσ i) (ht i))
  have hsquare : bins^2 ≤ 4*B^2*(∑ i ∈ small, σ i*t i)^2 := by
    nlinarith [sq_le_sq₀ hb (mul_nonneg (by positivity) hsms) |>.mpr hmass]
  have hcs' : (∑ i ∈ small, σ i*t i)^2 ≤ E*(∑ i ∈ small, (t i)^2) :=
    hCS.trans (mul_le_mul_of_nonneg_right hsumσ hsmt)
  have hbound : Q*bins^2 ≤ 4*B^2*E*C := by
    calc
      _ ≤ Q*(4*B^2*(∑ i ∈ small, σ i*t i)^2) := mul_le_mul_of_nonneg_left hsquare hQ.le
      _ ≤ Q*(4*B^2*(E*(∑ i ∈ small, (t i)^2))) := by gcongr
      _ = (4*B^2*E)*(Q*(∑ i ∈ small, (t i)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsm (by positivity)
  exact (not_lt_of_ge hbound) hsmall
end CannonCapacity
end
section
open Finset
namespace CannonCapacity
open scoped Classical
theorem weighted_separated_subset {ι : Type*} (S : Finset ι) (rel : ι → ι → Prop)
    (hself : ∀ i, rel i i) (hsymm : ∀ i j, rel i j → rel j i)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (N : ℕ)
    (hN : ∀ i ∈ S, (S.filter (rel i)).card ≤ N) :
    ∃ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ rel i j) ∧
      (∑ i ∈ S, w i) ≤ (N : ℝ) * ∑ i ∈ T, w i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := S.exists_max_image w hS
      let U := S.filter (fun j => ¬ rel i j)
      have hUS : U ⊆ S := filter_subset _ _
      have hiU : i ∉ U := by simp [U,hself]
      have hss : U ⊂ S := by
        refine ⟨hUS,?_⟩
        intro hh
        exact hiU (hh hi)
      obtain ⟨T,hTU,hsep,hbound⟩ := ih U hss
        (fun j hj => hw j (hUS hj)) (by
          intro j hj
          exact (Finset.card_le_card (Finset.filter_subset_filter _ hUS)).trans (hN j (hUS hj)))
      have hiT : i ∉ T := fun h => hiU (hTU h)
      refine ⟨insert i T,Finset.insert_subset_iff.mpr ⟨hi,hTU.trans hUS⟩,?_,?_⟩
      · intro j hj k hk hjk
        rcases mem_insert.mp hj with rfl | hjT
        · rcases mem_insert.mp hk with rfl | hk
          · exact fun _ => hjk rfl
          · exact (mem_filter.mp (hTU hk)).2
        · rcases mem_insert.mp hk with rfl | hk
          · exact fun h => (mem_filter.mp (hTU hjT)).2 (hsymm _ _ h)
          · exact hsep j hjT k hk hjk
      · have hnear : ∑ j ∈ S.filter (rel i), w j ≤ (N : ℝ)*w i := by
          calc
            _ ≤ ∑ j ∈ S.filter (rel i), w i := by
              exact Finset.sum_le_sum (fun j hj => hmax j (mem_filter.mp hj).1)
            _ = ((S.filter (rel i)).card : ℝ)*w i := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN i hi) (hw i hi)
        have hsplit : (∑ j ∈ S, w j) =
            (∑ j ∈ S.filter (rel i), w j) + ∑ j ∈ U, w j := by
          symm
          exact Finset.sum_filter_add_sum_filter_not S (rel i) w
        rw [hsplit,Finset.sum_insert hiT]
        nlinarith
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      simp [Finset.not_nonempty_iff_eq_empty.mp hS]
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
public def clip (a b x : ℝ) : ℝ := max a (min b x)
lemma clip_mono (a b : ℝ) : Monotone (clip a b) := by
  intro x y hxy
  exact max_le_max le_rfl (min_le_min le_rfl hxy)
lemma mem_clipped_iff {a b l u t : ℝ} (ht : t ∈ Ioo a b) :
    t ∈ Icc (clip a b l) (clip a b u) ↔ t ∈ Icc l u := by
  simp only [Set.mem_Icc,clip]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · by_contra hh
      have hh' : t < l := lt_of_not_ge hh
      have : t < min b l := lt_min ht.2 hh'
      exact (not_lt_of_ge ((le_max_right _ _).trans hl)) this
    · by_contra hh
      have hh' : u < t := lt_of_not_ge hh
      have : max a (min b u) < t := max_lt ht.1 (lt_of_le_of_lt (min_le_right _ _) hh')
      exact (not_lt_of_ge hu) this
  · rintro ⟨hl,hu⟩
    exact ⟨max_le ht.1.le ((min_le_right _ _).trans hl),
      (le_min ht.2.le hu).trans (le_max_right _ _)⟩
lemma clip_difference {a b l u : ℝ} (hab : a ≤ b) (hlu : l ≤ u) :
    clip a b u-clip a b l = max 0 (min b u-max a l) := by
  unfold clip
  rcases le_total l a with hla | hal
  · rw [min_eq_right (hla.trans hab),max_eq_left hla]
    rw [← max_sub_sub_right]
    simp only [sub_self,max_comm]
  · by_cases hlb : l ≤ b
    · rw [min_eq_right hlb,max_eq_right hal]
      have hmin : l ≤ min b u := le_min hlb hlu
      rw [max_eq_right (hal.trans hmin),max_eq_right (sub_nonneg.mpr hmin)]
    · have hbl := le_of_not_ge hlb
      simp only [min_eq_left (hbl.trans hlu),min_eq_left hbl,max_eq_right hab,sub_self,
        max_eq_right hal]
      exact (max_eq_left (by linarith)).symm
theorem clipped_bin_detection {ι β : Type*} [Fintype ι] [Fintype β]
    (lo hi t σ : ι → ℝ) (large : ι → Prop) (near : β → ι → Prop)
    (a b B : ℝ) (hab : a < b) (hlohi : ∀ i, lo i ≤ hi i)
    (hlen : ∀ i, clip a b (hi i)-clip a b (lo i) = (b-a)*t i)
    (hσ : ∀ i, 0 ≤ σ i)
    (hmult : ∀ i, ((univ.filter (fun z => near z i)).card : ℝ) ≤ B)
    (hunmarked : ∀ z s, s ∈ Ioo a b →
      (∀ i, large i → near z i → s ∈ Icc (lo i) (hi i) → False) →
      1 ≤ ∑ i, (Icc (lo i) (hi i)).indicator
        (fun _ : ℝ => if near z i ∧ ¬large i then σ i else 0) s) :
    (Fintype.card β : ℝ) ≤ B * ∑ i, (if large i then 1 else σ i)*t i := by
  apply bin_interval_detection near (fun i => clip a b (lo i))
    (fun i => clip a b (hi i)) (fun i => if large i then 1 else σ i) t
    a b B hab (fun i => clip_mono a b (hlohi i))
    (fun i => by split_ifs; norm_num; exact hσ i) hlen hmult
  intro z s hs
  by_cases hm : ∃ i, large i ∧ near z i ∧ s ∈ Icc (lo i) (hi i)
  · obtain ⟨i,hiL,hiN,hit⟩ := hm
    calc
      1 = (Icc (clip a b (lo i)) (clip a b (hi i))).indicator
          (fun _ : ℝ => if near z i then if large i then 1 else σ i else 0) s := by
        rw [indicator_of_mem ((mem_clipped_iff hs).mpr hit),if_pos hiN,if_pos hiL]
      _ ≤ ∑ j, (Icc (clip a b (lo j)) (clip a b (hi j))).indicator
          (fun _ : ℝ => if near z j then if large j then 1 else σ j else 0) s := by
        apply single_le_sum _ (mem_univ i)
        intro j _
        apply Set.indicator_nonneg
        intro _ _
        split_ifs; norm_num; exact hσ j; exact le_rfl
  · apply (hunmarked z s hs (by simpa only [not_exists,not_and] using hm)).trans
    apply sum_le_sum
    intro i _
    by_cases hit : s ∈ Icc (lo i) (hi i)
    · rw [indicator_of_mem hit,indicator_of_mem ((mem_clipped_iff hs).mpr hit)]
      by_cases hn : near z i <;> by_cases hl : large i <;> simp [hn,hl]
    · rw [indicator_of_notMem hit,indicator_of_notMem (fun hh => hit ((mem_clipped_iff hs).mp hh))]
theorem separated_capacity_of_detection {X : Type*} [MetricSpace X]
    {ι β : Type*} [Fintype ι] [Fintype β]
    (q : ι → X) (lo hi t σ : ι → ℝ) (near : β → ι → Prop)
    (a b B L Q E H r : ℝ) (N : ℕ) (hab : a < b)
    (hlohi : ∀ i, lo i ≤ hi i) (ht : ∀ i, 0 ≤ t i)
    (hlen : ∀ i, clip a b (hi i)-clip a b (lo i) = (b-a)*t i)
    (hσ : ∀ i, 0 ≤ σ i) (hL : 0 < L) (hQ : 0 < Q) (hB : 0 < B) (hE : 0 ≤ E)
    (hHr : 0 ≤ H*r) (hN : 0 < N)
    (hdegree : ∀ i, (univ.filter (fun j => dist (q i) (q j) ≤ H*r)).card ≤ N)
    (hmult : ∀ i, ((univ.filter (fun z => near z i)).card : ℝ) ≤ B)
    (henergy : ∑ i, (σ i)^2 ≤ E)
    (hlarge : 2*B*N ≤ L*Fintype.card β)
    (hsmall : 4*B^2*E*N < Q*(Fintype.card β : ℝ)^2)
    (hunmarked : ∀ z s, s ∈ Ioo a b →
      (∀ i, L ≤ Q*t i → near z i → s ∈ Icc (lo i) (hi i) → False) →
      1 ≤ ∑ i, (Icc (lo i) (hi i)).indicator
        (fun _ : ℝ => if near z i ∧ ¬L ≤ Q*t i then σ i else 0) s) :
    ∃ S : Finset ι, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*r < dist (q i) (q j)) ∧
      1 ≤ ∑ i ∈ S, min (L*t i) (Q*(t i)^2) := by
  have hdetect := clipped_bin_detection lo hi t σ (fun i => L ≤ Q*t i) near a b B
    hab hlohi hlen hσ hmult hunmarked
  have hcap := mixed_capacity_of_detection t σ ht hσ hL hQ (by positivity : (0:ℝ) ≤ N)
    hB hE (by positivity) henergy hlarge hsmall hdetect
  obtain ⟨S,hS,hsep,hbound⟩ := weighted_separated_subset univ
    (fun i j => dist (q i) (q j) ≤ H*r) (by simpa using fun _i : ι => hHr)
    (fun i j h => by simpa only [dist_comm] using h)
    (fun i => min (L*t i) (Q*(t i)^2))
    (fun i _ => le_min (mul_nonneg hL.le (ht i)) (mul_nonneg hQ.le (sq_nonneg _))) N
    (fun i _ => hdegree i)
  refine ⟨S,fun i hi j hj hij => lt_of_not_ge (hsep i hi j hj hij),?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  nlinarith [hcap.trans hbound]
end CannonCapacity
end
section
section
open Set MeasureTheory
open scoped BigOperators
open Set unitInterval
namespace CannonAnnular
theorem radial_subinterval (g : I → ℝ) (hg : Continuous g)
    (r s : ℝ) (hrs : r < s) (hzero : g 0 ≤ r) (hone : s ≤ g 1) :
    ∃ a b : I, a < b ∧ g a = r ∧ g b = s ∧
      ∀ t ∈ Icc a b, g t ∈ Icc r s := by
  have hnon : (g ⁻¹' {s}).Nonempty := by
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from zero_le)
      hg.continuousOn ⟨hzero.trans hrs.le, hone⟩
    exact ⟨t, ht⟩
  have hc : IsCompact (g ⁻¹' {s}) := (isClosed_singleton.preimage hg).isCompact
  obtain ⟨b, hb, hbmin⟩ := hc.exists_isMinOn hnon continuous_id.continuousOn
  have hgb : g b = s := hb
  have hnonr : (Icc (0:I) b ∩ g ⁻¹' {r}).Nonempty := by
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (show (0:I) ≤ b from zero_le) hg.continuousOn
      ⟨hzero, hgb ▸ hrs.le⟩
    exact ⟨t, ht, htr⟩
  have hcr : IsCompact (Icc (0:I) b ∩ g ⁻¹' {r}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  obtain ⟨a, ha, hamax⟩ := hcr.exists_isMaxOn hnonr continuous_id.continuousOn
  have hga : g a = r := ha.2
  have hab : a < b := lt_of_le_of_ne ha.1.2 (by intro he; rw [he, hgb] at hga; exact hrs.ne hga.symm)
  refine ⟨a, b, hab, hga, hgb, ?_⟩
  intro t ht
  constructor
  · by_contra hn
    have hlt : g t < r := lt_of_not_ge hn
    obtain ⟨z, hz, hzr⟩ := intermediate_value_Icc ht.2 hg.continuousOn
      ⟨hlt.le, hgb ▸ hrs.le⟩
    have hza : z ≤ a := hamax ⟨⟨zero_le, hz.2⟩, hzr⟩
    have htz : t < z := lt_of_le_of_ne hz.1 (by intro he; rw [← he] at hzr; exact hlt.ne hzr)
    exact (not_lt_of_ge (hza.trans ht.1)) htz
  · by_contra hn
    have hlt : s < g t := lt_of_not_ge hn
    obtain ⟨z, hz, hzs⟩ := intermediate_value_Icc (show (0:I) ≤ t from zero_le) hg.continuousOn
      ⟨hzero.trans hrs.le, hlt.le⟩
    have hbz : b ≤ z := hbmin hzs
    have hzt : z < t := lt_of_le_of_ne hz.2 (by intro he; rw [he] at hzs; exact hlt.ne' hzs)
    exact (not_lt_of_ge (ht.2.trans hbz)) hzt
end CannonAnnular
namespace CannonAnnular
theorem radial_subpath {X : Type*} [PseudoMetricSpace X] (o x y : X)
    (p : Path x y) (r s : ℝ) (hrs : r < s)
    (hx : dist x o ≤ r) (hy : s ≤ dist y o) :
    ∃ u v : X, ∃ q : Path u v,
      Set.range q ⊆ Set.range p ∧ dist u o = r ∧ dist v o = s ∧
      s-r ≤ dist u v ∧ ∀ t, dist (q t) o ∈ Icc r s := by
  obtain ⟨a, b, hab, ha, hb, hbetween⟩ := radial_subinterval
    (fun t => dist (p t) o) (p.continuous.dist continuous_const) r s hrs
    (by simpa using hx) (by simpa using hy)
  refine ⟨p a, p b, p.subpath a b, ?_, ha, hb, ?_, ?_⟩
  · rw [Path.range_subpath_of_le _ _ _ hab.le]
    exact Set.image_subset_range _ _
  · have hh := dist_triangle (p b) (p a) o
    rw [dist_comm (p b) (p a), ha, hb] at hh
    linarith
  · intro t
    have ht : (p.subpath a b) t ∈ Set.range (p.subpath a b) := Set.mem_range_self _
    rw [Path.range_subpath_of_le _ _ _ hab.le] at ht
    obtain ⟨z, hz, hzt⟩ := ht
    rw [← hzt]
    exact hbetween z hz
theorem continuum_neighborhood_path {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {K V : Set X} (hK : IsPreconnected K)
    (hV : IsOpen V) (hKV : K ⊆ V) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    JoinedIn V x y := by
  let : PreconnectedSpace K := Subtype.preconnectedSpace hK
  let : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  let f : K → V := fun z => ⟨z.val, hKV z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hconn : IsPreconnected (Set.range f) := isPreconnected_range hf
  have hmem : f ⟨y,hy⟩ ∈ connectedComponent (f ⟨x,hx⟩) :=
    hconn.subset_connectedComponent ⟨⟨x,hx⟩, rfl⟩ ⟨⟨y,hy⟩, rfl⟩
  rw [← pathComponent_eq_connectedComponent] at hmem
  obtain ⟨p⟩ := hmem
  exact ⟨p.map continuous_subtype_val, fun t => (p t).property⟩
theorem annular_path_near_continuum {X : Type*} [PseudoMetricSpace X]
    [LocallyPathConnectedSpace X] (o : X) (r s : ℝ) (hrs : r < s)
    (K V : Set X) (hK : IsPreconnected K) (hV : IsOpen V) (hKV : K ⊆ V)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    (hxr : dist x o ≤ r) (hys : s ≤ dist y o) :
    ∃ u v : X, ∃ q : Path u v,
      Set.range q ⊆ V ∧ dist u o = r ∧ dist v o = s ∧
      s-r ≤ dist u v ∧ ∀ t, dist (q t) o ∈ Icc r s := by
  obtain ⟨p, hp⟩ := continuum_neighborhood_path hK hV hKV hx hy
  obtain ⟨u, v, q, hqp, hu, hv, huv, hq⟩ := radial_subpath o x y p r s hrs hxr hys
  refine ⟨u, v, q, ?_, hu, hv, huv, hq⟩
  rintro z hz
  obtain ⟨t, rfl⟩ := hqp hz
  exact hp t
end CannonAnnular
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.Cost ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
namespace CannonCells
open Set
variable {X ι : Type*} [Fintype ι]
public noncomputable def cost (C : ι → Set X) (w : ι → ℝ) (A : Set X) : ℝ :=
  ∑ i ∈ indices C A, w i
lemma cost_nonneg (C : ι → Set X) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Set X) :
    0 ≤ cost C w A := Finset.sum_nonneg (fun i _ => hw i)
lemma indices_mono (C : ι → Set X) {A B : Set X} (h : A ⊆ B) : indices C A ⊆ indices C B := by
  intro i hi
  obtain ⟨x,hx,hxi⟩ := (mem_indices C A i).mp hi
  exact (mem_indices C B i).mpr ⟨x,h hx,hxi⟩
lemma cost_mono (C : ι → Set X) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A B : Set X} (h : A ⊆ B) : cost C w A ≤ cost C w B := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (indices_mono C h) (fun i _ _ => hw i)
lemma indices_union [DecidableEq ι] (C : ι → Set X) (A B : Set X) :
    indices C (A ∪ B) = indices C A ∪ indices C B := by
  classical
  ext i
  simp only [mem_indices,Finset.mem_union,union_inter_distrib_right,union_nonempty]
lemma cost_union_le (C : ι → Set X) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (A B : Set X) :
    cost C w (A ∪ B) ≤ cost C w A + cost C w B := by
  classical
  unfold cost
  rw [indices_union]
  have h := Finset.sum_union_inter (s₁ := indices C A) (s₂ := indices C B) (f := w)
  have hn : 0 ≤ ∑ i ∈ indices C A ∩ indices C B, w i :=
    Finset.sum_nonneg (fun i _ => hw i)
  linarith
end CannonCells
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.PathCosts ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
namespace CannonPotential
open Set CannonCells
variable {X ι : Type*} [TopologicalSpace X] [PathConnectedSpace X] [Fintype ι]
variable (C : ι → Set X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
public def pathCosts (A : Set X) (x : X) : Set ℝ :=
  {c | ∃ a ∈ A, ∃ p : Path a x, cost C w (range p) = c}
public noncomputable def distanceFrom (A : Set X) (x : X) : ℝ := sInf (pathCosts C w A x)
lemma pathCosts_nonempty {A : Set X} (hA : A.Nonempty) (x : X) :
    (pathCosts C w A x).Nonempty := by
  obtain ⟨a,ha⟩ := hA
  let p := PathConnectedSpace.somePath a x
  exact ⟨cost C w (range p),a,ha,p,rfl⟩
include hw
omit [PathConnectedSpace X] in
lemma pathCosts_bddBelow (A : Set X) (x : X) : BddBelow (pathCosts C w A x) := by
  refine ⟨0,?_⟩
  rintro c ⟨a,ha,p,rfl⟩
  exact cost_nonneg C hw _
lemma distanceFrom_nonneg {A : Set X} (hA : A.Nonempty) (x : X) :
    0 ≤ distanceFrom C w A x := by
  apply le_csInf (pathCosts_nonempty C w hA x)
  rintro c ⟨a,ha,p,rfl⟩
  exact cost_nonneg C hw _
omit [PathConnectedSpace X] in
lemma distanceFrom_le_path {A : Set X} {a x : X} (ha : a ∈ A) (p : Path a x) :
    distanceFrom C w A x ≤ cost C w (range p) :=
  csInf_le (pathCosts_bddBelow C w hw A x) ⟨a,ha,p,rfl⟩
lemma distanceFrom_triangle {A : Set X} (hA : A.Nonempty) {x y : X} (p : Path x y) :
    distanceFrom C w A y ≤ distanceFrom C w A x + cost C w (range p) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  have hc : distanceFrom C w A x < b - cost C w (range p) := by linarith
  obtain ⟨c,⟨a,ha,q,rfl⟩,hc⟩ :=
    (csInf_lt_iff (pathCosts_bddBelow C w hw A x) (pathCosts_nonempty C w hA x)).mp hc
  have h₁ := distanceFrom_le_path C w hw ha (q.trans p)
  rw [Path.trans_range] at h₁
  have h₂ := cost_union_le C hw (range q) (range p)
  linarith
public noncomputable def raw (A : Set X) (x : X) : ℝ := by
  classical
  exact if x ∈ A then 0 else min 1 (distanceFrom C w A x)
omit hw [PathConnectedSpace X] in
lemma raw_on_top {A : Set X} {x : X} (hx : x ∈ A) : raw C w A x = 0 := by
  classical
  simp [raw,hx]
lemma raw_bounds {A : Set X} (hA : A.Nonempty) (x : X) : raw C w A x ∈ Icc 0 1 := by
  classical
  by_cases hx : x ∈ A
  · simp [raw,hx]
  · simp only [raw,if_neg hx,mem_Icc]
    exact ⟨le_min zero_le_one (distanceFrom_nonneg C w hw hA x),min_le_left _ _⟩
lemma raw_le_add_cost {A : Set X} (hA : A.Nonempty) {x y : X} (p : Path x y) :
    raw C w A y ≤ raw C w A x + cost C w (range p) := by
  classical
  have hn := cost_nonneg C hw (range p)
  by_cases hy : y ∈ A
  · rw [raw_on_top C w hy]
    exact add_nonneg (raw_bounds C w hw hA x).1 hn
  by_cases hx : x ∈ A
  · rw [raw_on_top C w hx,zero_add]
    simp only [raw,if_neg hy]
    exact (min_le_right _ _).trans (distanceFrom_le_path C w hw hx p)
  simp only [raw,if_neg hx,if_neg hy]
  have ht := distanceFrom_triangle C w hw hA p
  by_cases hb : distanceFrom C w A x ≤ 1
  · rw [min_eq_right hb]
    exact (min_le_right _ _).trans ht
  · rw [min_eq_left (le_of_not_ge hb)]
    exact (min_le_left _ _).trans (by linarith)
theorem raw_path_variation {A : Set X} (hA : A.Nonempty) {x y : X} (p : Path x y) :
    |raw C w A x - raw C w A y| ≤ cost C w (range p) := by
  have h₁ := raw_le_add_cost C w hw hA p
  have h₂ := raw_le_add_cost C w hw hA p.symm
  rw [Path.symm_range] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
omit hw in
lemma raw_on_bottom {A B : Set X} (hA : A.Nonempty) (hAB : Disjoint A B)
    (hadm : ∀ a ∈ A, ∀ b ∈ B, ∀ p : Path a b, 1 ≤ cost C w (range p))
    {b : X} (hb : b ∈ B) : raw C w A b = 1 := by
  classical
  have hba : b ∉ A := fun ha => Set.disjoint_left.mp hAB ha hb
  simp only [raw,if_neg hba]
  apply min_eq_left
  apply le_csInf (pathCosts_nonempty C w hA b)
  rintro c ⟨a,ha,p,rfl⟩
  exact hadm a ha b hb p
end CannonPotential
open Set unitInterval
namespace CannonBands
open Set unitInterval
variable {X : Type*} [TopologicalSpace X]
lemma last_level_suffix (g : I → ℝ) (hg : Continuous g) (a : ℝ)
    (hne : ∃ t, g t = a) (hone : a ≤ g 1) :
    ∃ s : I, g s = a ∧ ∀ t, s ≤ t → a ≤ g t := by
  have hK : IsCompact (g ⁻¹' {a}) := (isClosed_singleton.preimage hg).isCompact
  obtain ⟨s,hs,hmax⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨s,hs,?_⟩
  intro t ht
  by_contra hn
  have hlt := lt_of_not_ge hn
  obtain ⟨z,hz,hza⟩ := intermediate_value_Icc (show t ≤ (1:I) from t.property.2)
    hg.continuousOn ⟨hlt.le,hone⟩
  have hzs : z ≤ s := hmax hza
  have hst : s < t := lt_of_le_of_ne ht (by intro he; rw [← he,hs] at hlt; exact lt_irrefl _ hlt)
  exact (not_lt_of_ge hzs) (hst.trans_le hz.1)
lemma value_le_cost_of_top
    (g : X → ℝ) (hg : Continuous g) (a b : ℝ)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hTop : ∀ x, g x ≤ a → f x = 0)
    (c : Set X → ℝ) (hc0 : ∀ S, 0 ≤ c S)
    (hcmono : ∀ S T, S ⊆ T → c S ≤ c T)
    (hcore : ∀ u v : X, ∀ p : Path u v,
      (∀ t, g (p t) ∈ Icc a b) → |f u-f v| ≤ c (range p))
    {u v : X} (p : Path u v) (hup : ∀ t, g (p t) ≤ b)
    (htop : ∃ t, g (p t) ≤ a) (t : I) : f (p t) ≤ c (range p) := by
  by_cases ht : g (p t) ≤ a
  · rw [hTop _ ht]
    exact hc0 _
  obtain ⟨s,hs⟩ := htop
  let q := p.subpath s t
  have hstart : g (q 0) ≤ a := by simpa [q] using hs
  have hend : a ≤ g (q 1) := by simpa [q] using le_of_not_ge ht
  have hne : ∃ z, g (q z) = a := by
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from zero_le)
      (hg.comp q.continuous).continuousOn ⟨hstart,hend⟩
    exact ⟨z,hz⟩
  obtain ⟨s',hs',hafter⟩ := last_level_suffix (fun z => g (q z))
    (hg.comp q.continuous) a hne hend
  have hqr : range q ⊆ range p := by
    rw [show range q = p '' uIcc s t from Path.range_subpath p s t]
    exact image_subset_range _ _
  have hq'r : range (q.subpath s' 1) ⊆ range q := by
    rw [Path.range_subpath]
    exact image_subset_range _ _
  have hq := hcore (q s') (q 1) (q.subpath s' 1) (by
    intro z
    have hz : (q.subpath s' 1) z ∈ range (q.subpath s' 1) := mem_range_self z
    rw [Path.range_subpath_of_le _ _ _ (show s' ≤ (1:I) from s'.property.2)] at hz
    obtain ⟨w,hw,hwz⟩ := hz
    rw [← hwz]
    refine ⟨hafter w hw.1,?_⟩
    obtain ⟨z,hz⟩ := hqr (mem_range_self w)
    rw [← hz]
    exact hup z)
  rw [hTop _ hs'.le,zero_sub,abs_neg,abs_of_nonneg (hf0 _)] at hq
  have hh := hq.trans (hcmono _ _ (hq'r.trans hqr))
  simpa [q] using hh
theorem extended_path_variation
    (g : X → ℝ) (hg : Continuous g) (a b : ℝ) (hab : a < b)
    (f : X → ℝ) (hf : ∀ x, f x ∈ Icc 0 1)
    (hTop : ∀ x, g x ≤ a → f x = 0) (hBot : ∀ x, b ≤ g x → f x = 1)
    (c : Set X → ℝ) (hc0 : ∀ S, 0 ≤ c S)
    (hcmono : ∀ S T, S ⊆ T → c S ≤ c T)
    (hcore : ∀ u v : X, ∀ p : Path u v,
      (∀ t, g (p t) ∈ Icc a b) → |f u-f v| ≤ c (range p))
    {u v : X} (p : Path u v) : |f u-f v| ≤ c (range p) := by
  by_cases hT : ∃ t, g (p t) ≤ a
  · by_cases hB : ∃ t, b ≤ g (p t)
    · obtain ⟨s,hs⟩ := hT
      obtain ⟨t,ht⟩ := hB
      let q := p.subpath s t
      obtain ⟨v₀,v₁,hv,hv₀,hv₁,hbetween⟩ := CannonAnnular.radial_subinterval
        (fun z => g (q z)) (hg.comp q.continuous) a b hab
        (by simpa [q] using hs) (by simpa [q] using ht)
      have hsq : range (q.subpath v₀ v₁) ⊆ range q := by
        rw [Path.range_subpath]
        exact image_subset_range _ _
      have hsp : range q ⊆ range p := by
        rw [show range q = p '' uIcc s t from Path.range_subpath p s t]
        exact image_subset_range _ _
      have hc := hcore (q v₀) (q v₁) (q.subpath v₀ v₁) (by
        intro z
        have hz : (q.subpath v₀ v₁) z ∈ range (q.subpath v₀ v₁) := mem_range_self z
        rw [Path.range_subpath_of_le _ _ _ hv.le] at hz
        obtain ⟨w,hw,hwz⟩ := hz
        rw [← hwz]
        exact hbetween w hw)
      rw [hTop _ hv₀.le,hBot _ hv₁.ge] at hc
      norm_num only [zero_sub,abs_neg,abs_one] at hc
      have hc' := hc.trans (hcmono _ _ (hsq.trans hsp))
      apply le_trans _ hc'
      exact abs_sub_le_iff.mpr ⟨by linarith [(hf u).2,(hf v).1],by linarith [(hf v).2,(hf u).1]⟩
    · have hup : ∀ t, g (p t) ≤ b := by
        intro t
        exact (lt_of_not_ge (fun ht => hB ⟨t,ht⟩)).le
      have hval := value_le_cost_of_top g hg a b f (fun x => (hf x).1) hTop
        c hc0 hcmono hcore p hup hT
      have hu : f u ≤ c (range p) := by simpa using hval 0
      have hv : f v ≤ c (range p) := by simpa using hval 1
      exact abs_sub_le_iff.mpr ⟨by linarith [(hf v).1],by linarith [(hf u).1]⟩
  · by_cases hB : ∃ t, b ≤ g (p t)
    · have hcore' : ∀ u v : X, ∀ p : Path u v,
          (∀ t, -g (p t) ∈ Icc (-b) (-a)) →
          |(1-f u)-(1-f v)| ≤ c (range p) := by
        intro u v p hp
        have hh := hcore u v p (fun t => ⟨by linarith [(hp t).2],by linarith [(hp t).1]⟩)
        simpa only [sub_sub_sub_cancel_left,abs_sub_comm] using hh
      have hval := value_le_cost_of_top (fun x => -g x) hg.neg (-b) (-a)
        (fun x => 1-f x) (fun x => by linarith [(hf x).2])
        (fun x hx => by rw [hBot x (by linarith)]; ring)
        c hc0 hcmono hcore' p (fun t => by
          have ht : a < g (p t) := lt_of_not_ge (fun ht => hT ⟨t,ht⟩)
          linarith) (by obtain ⟨t,ht⟩ := hB; exact ⟨t,by linarith⟩)
      have hu : 1-f u ≤ c (range p) := by simpa using hval 0
      have hv : 1-f v ≤ c (range p) := by simpa using hval 1
      exact abs_sub_le_iff.mpr ⟨by linarith [(hf u).2],by linarith [(hf v).2]⟩
    · apply hcore u v p
      intro t
      exact ⟨(lt_of_not_ge (fun ht => hT ⟨t,ht⟩)).le,
        (lt_of_not_ge (fun ht => hB ⟨t,ht⟩)).le⟩
end CannonBands
namespace CannonBands
open Set CannonCells CannonPotential
variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
public abbrev Strip (g : X → ℝ) (a b : ℝ) := {x : X // g x ∈ Icc a b}
public def extend (g : X → ℝ) (a b : ℝ) (f : Strip g a b → ℝ) (x : X) : ℝ := by
  classical
  exact if hx : g x ∈ Icc a b then f ⟨x,hx⟩ else if g x ≤ a then 0 else 1
omit [TopologicalSpace X] in
lemma extend_on_strip (g : X → ℝ) (a b : ℝ) (f : Strip g a b → ℝ) (x : X)
    (hx : g x ∈ Icc a b) : extend g a b f x = f ⟨x,hx⟩ := by
  simp [extend,hx]
omit [TopologicalSpace X] in
lemma extend_bounds (g : X → ℝ) (a b : ℝ) (f : Strip g a b → ℝ)
    (hf : ∀ x, f x ∈ Icc 0 1) (x : X) : extend g a b f x ∈ Icc 0 1 := by
  classical
  unfold extend
  split
  · exact hf _
  · split <;> norm_num
omit [TopologicalSpace X] in
lemma extend_top (g : X → ℝ) (a b : ℝ) (f : Strip g a b → ℝ)
    (hf : ∀ x, g x.val = a → f x = 0) (x : X) (hx : g x ≤ a) :
    extend g a b f x = 0 := by
  classical
  unfold extend
  split
  · exact hf _ (le_antisymm hx ‹g x ∈ Icc a b›.1)
  · simp
omit [TopologicalSpace X] in
lemma extend_bottom (g : X → ℝ) (a b : ℝ) (hab : a < b) (f : Strip g a b → ℝ)
    (hf : ∀ x, g x.val = b → f x = 1) (x : X) (hx : b ≤ g x) :
    extend g a b f x = 1 := by
  classical
  unfold extend
  split
  · exact hf _ (le_antisymm ‹g x ∈ Icc a b›.2 hx)
  · simp [show ¬g x ≤ a by linarith]
omit [TopologicalSpace X] in
lemma cost_preimage_image {Y : Type*} (e : Y → X) (C : ι → Set X) (w : ι → ℝ)
    (A : Set Y) : cost (fun i => e ⁻¹' C i) w A = cost C w (e '' A) := by
  unfold cost
  congr 1
  ext i
  rw [mem_indices,mem_indices]
  constructor
  · rintro ⟨x,hx,hc⟩
    exact ⟨e x,⟨x,hx,rfl⟩,hc⟩
  · rintro ⟨z,⟨x,hx,rfl⟩,hc⟩
    exact ⟨x,hx,hc⟩
public def stripPath (g : X → ℝ) (a b : ℝ) {u v : X} (p : Path u v)
    (hp : ∀ t, g (p t) ∈ Icc a b) :
    Path (⟨u,by simpa using hp 0⟩ : Strip g a b) ⟨v,by simpa using hp 1⟩ where
  toFun := fun t => ⟨p t,hp t⟩
  continuous_toFun := p.continuous.subtype_mk hp
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target
lemma stripPath_image_range (g : X → ℝ) (a b : ℝ) {u v : X} (p : Path u v)
    (hp : ∀ t, g (p t) ∈ Icc a b) :
    Subtype.val '' range (stripPath g a b p hp) = range p := by
  rw [← range_comp]
  rfl
public def rawExtended (g : X → ℝ) (a b : ℝ) (C : ι → Set X) (w : ι → ℝ)
    [PathConnectedSpace (Strip g a b)] : X → ℝ :=
  extend g a b (raw (fun i => Subtype.val ⁻¹' C i) w {x : Strip g a b | g x.val = a})
theorem rawExtended_properties
    (g : X → ℝ) (hg : Continuous g) (a b : ℝ) (hab : a < b)
    (C : ι → Set X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    [PathConnectedSpace (Strip g a b)]
    (hTop : ({x : Strip g a b | g x.val = a} : Set (Strip g a b)).Nonempty)
    (hcross : ∀ u : Strip g a b, g u.val = a → ∀ v : Strip g a b, g v.val = b →
      ∀ p : Path u v, 1 ≤ cost (fun i => Subtype.val ⁻¹' C i) w (range p)) :
    (∀ x, rawExtended g a b C w x ∈ Icc 0 1) ∧
    (∀ x, g x ≤ a → rawExtended g a b C w x = 0) ∧
    (∀ x, b ≤ g x → rawExtended g a b C w x = 1) ∧
    (∀ u v : X, ∀ p : Path u v,
      |rawExtended g a b C w u-rawExtended g a b C w v| ≤ cost C w (range p)) := by
  let C' : ι → Set (Strip g a b) := fun i => Subtype.val ⁻¹' C i
  let A : Set (Strip g a b) := {x | g x.val = a}
  let B : Set (Strip g a b) := {x | g x.val = b}
  have hbare : ∀ x, raw C' w A x ∈ Icc 0 1 := raw_bounds C' w hw hTop
  have hA : ∀ x : Strip g a b, g x.val = a → raw C' w A x = 0 := by
    intro x hx
    exact raw_on_top C' w hx
  have hB : ∀ x : Strip g a b, g x.val = b → raw C' w A x = 1 := by
    intro x hx
    apply raw_on_bottom C' w hTop (B := B) _ hcross hx
    rw [Set.disjoint_left]
    intro z hzA hzB
    exact hab.ne (hzA.symm.trans hzB)
  have hbnd : ∀ x, rawExtended g a b C w x ∈ Icc 0 1 :=
    extend_bounds g a b _ hbare
  have htop : ∀ x, g x ≤ a → rawExtended g a b C w x = 0 :=
    extend_top g a b _ hA
  have hbot : ∀ x, b ≤ g x → rawExtended g a b C w x = 1 :=
    extend_bottom g a b hab _ hB
  refine ⟨hbnd,htop,hbot,?_⟩
  intro u v p
  apply extended_path_variation g hg a b hab _ hbnd htop hbot (cost C w)
    (cost_nonneg C hw) (fun _ _ h => cost_mono C hw h) _ p
  intro u v q hq
  let q' := stripPath g a b q hq
  have hh := raw_path_variation C' w hw hTop q'
  have hu : g u ∈ Icc a b := by simpa using hq 0
  have hv : g v ∈ Icc a b := by simpa using hq 1
  change |extend g a b (raw C' w A) u-extend g a b (raw C' w A) v| ≤ _
  rw [extend_on_strip g a b _ u hu,extend_on_strip g a b _ v hv]
  apply hh.trans
  change cost (fun i => Subtype.val ⁻¹' C i) w (range (stripPath g a b q hq)) ≤ _
  rw [cost_preimage_image,stripPath_image_range]
end CannonBands
namespace CannonBands
open Set unitInterval
public abbrev ChartSquare := I × I
public def height (z : ChartSquare) : ℝ := z.2
public def stripHomeomorph (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    Strip height a b ≃ₜ I × Icc a b where
  toFun := fun z => (z.val.1,⟨z.val.2,z.property⟩)
  invFun := fun z => ⟨(z.1,⟨z.2.val,⟨ha.trans z.2.property.1,z.2.property.2.trans hb⟩⟩),
    z.2.property⟩
  left_inv := by intro z; rfl
  right_inv := by intro z; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
lemma strip_pathConnected (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    PathConnectedSpace (Strip height a b) := by
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
  let : PathConnectedSpace (Icc a b) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc a b).isPathConnected ⟨a,le_rfl,hab⟩)
  exact (stripHomeomorph a b ha hb).symm.surjective.pathConnectedSpace
    (stripHomeomorph a b ha hb).symm.continuous
lemma strip_top_nonempty (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ({x : Strip height a b | height x.val = a} : Set (Strip height a b)).Nonempty := by
  exact ⟨⟨(0,⟨a,ha,hab.trans hb⟩),le_rfl,hab⟩,rfl⟩
end CannonBands
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.Square ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
namespace CannonPlanar
public abbrev Square := I × I
public def clampSquare (z : ℝ × ℝ) : Square :=
  (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2)
lemma continuous_clampSquare : Continuous clampSquare :=
  (continuous_projIcc.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd)
lemma clampSquare_coe (z : Square) : clampSquare (z.1, z.2) = z := by
  ext <;> simp [clampSquare, projIcc_of_mem, z.1.property, z.2.property]
theorem square_root {g : Square → ℂ} (hg : Continuous g) (h0 : ∀ z, g z ≠ 0) :
    ∃ f : Square → ℂ, Continuous f ∧ ∀ z, f z ^ 2 = g z := by
  let G : ℝ × ℝ → ℂ := g ∘ clampSquare
  have hG : Continuous G := hg.comp continuous_clampSquare
  have huc : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    let : ContractibleSpace (univ : Set (ℝ × ℝ)) :=
      (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))).contractibleSpace univ_nonempty
    change SimplyConnectedSpace (univ : Set (ℝ × ℝ))
    infer_instance
  obtain ⟨f, hf, hp⟩ := Complex.exists_continuousOn_pow_eq huc isOpen_univ
    hG.continuousOn (by rintro ⟨z, _, hz⟩; exact h0 _ hz) (n := 2) (by decide)
  refine ⟨fun z => f (z.1, z.2), (continuousOn_univ.mp hf).comp ?_, ?_⟩
  · exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  · intro z
    simpa [G, Function.comp_def, clampSquare_coe] using hp (z.1, z.2)
lemma positive_everywhere {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) {x : X}
    (hx : 0 < f x) : ∀ y, 0 < f y := by
  intro y
  by_contra hn
  have hy : f y ≤ 0 := le_of_not_gt hn
  obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value
    (mem_univ y) (mem_univ x) hf.continuousOn ⟨hy, hx.le⟩
  exact h0 z hz
lemma squared_parts {g f : Square → ℂ} (hp : ∀ z, f z ^ 2 = g z) (z : Square) :
    (f z).re ^ 2 - (f z).im ^ 2 = (g z).re ∧
      2 * (f z).re * (f z).im = (g z).im := by
  have hr := congrArg Complex.re (hp z)
  have hi := congrArg Complex.im (hp z)
  simp only [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  constructor <;> nlinarith
theorem square_zero {g : Square → ℂ} (hg : Continuous g)
    (hL : ∀ t, (g (0, t)).re ≤ 0) (hR : ∀ t, 0 ≤ (g (1, t)).re)
    (hB : ∀ s, (g (s, 0)).im ≤ 0) (hT : ∀ s, 0 ≤ (g (s, 1)).im) :
    ∃ z, g z = 0 := by
  by_contra hn
  have h0 : ∀ z, g z ≠ 0 := by simpa only [not_exists] using hn
  obtain ⟨f, hf, hp⟩ := square_root hg h0
  have fnz : ∀ z, (f z).re ≠ 0 ∨ (f z).im ≠ 0 := by
    intro z
    by_contra hz
    simp only [not_or, not_not] at hz
    have : f z = 0 := Complex.ext hz.1 hz.2
    exact h0 z (by rw [← hp z, this]; simp)
  have hright : ∀ t, (f (1, t)).re ≠ 0 := by
    intro t ht
    have he := (squared_parts hp (1, t)).1
    have h := hR t
    have hi : (f (1, t)).im = 0 := by nlinarith [sq_nonneg (f (1, t)).im]
    exact (fnz (1, t)).elim (fun hh => hh ht) (fun hh => hh hi)
  have hleft : ∀ t, (f (0, t)).im ≠ 0 := by
    intro t ht
    have he := (squared_parts hp (0, t)).1
    have h := hL t
    have hr : (f (0, t)).re = 0 := by nlinarith [sq_nonneg (f (0, t)).re]
    exact (fnz (0, t)).elim (fun hh => hh hr) (fun hh => hh ht)
  have hbottom : ∀ s, (f (s, 0)).re - (f (s, 0)).im ≠ 0 := by
    intro s hs
    have he := (squared_parts hp (s, 0)).2
    have h := hB s
    have hr : (f (s, 0)).re = 0 := by nlinarith [sq_nonneg (f (s, 0)).re]
    have hi : (f (s, 0)).im = 0 := by linarith
    exact (fnz (s, 0)).elim (fun hh => hh hr) (fun hh => hh hi)
  have htop : ∀ s, (f (s, 1)).re + (f (s, 1)).im ≠ 0 := by
    intro s hs
    have he := (squared_parts hp (s, 1)).2
    have h := hT s
    have hr : (f (s, 1)).re = 0 := by nlinarith [sq_nonneg (f (s, 1)).re]
    have hi : (f (s, 1)).im = 0 := by linarith
    exact (fnz (s, 1)).elim (fun hh => hh hr) (fun hh => hh hi)
  have impossible : ∀ f : Square → ℂ, Continuous f →
      (∀ z, f z ^ 2 = g z) →
      (∀ t, (f (1,t)).re ≠ 0) → (∀ t, (f (0,t)).im ≠ 0) →
      (∀ s, (f (s,0)).re - (f (s,0)).im ≠ 0) →
      (∀ s, (f (s,1)).re + (f (s,1)).im ≠ 0) →
      0 < (f (1,0)).re → False := by
    intro f hf hp hright hleft hbottom htop hr0
    have hr1 : 0 < (f (1,1)).re := positive_everywhere
      (Complex.continuous_re.comp (hf.comp (continuous_const.prodMk continuous_id))) hright hr0 1
    have hbim : (f (1,0)).im ≤ 0 := by
      have he := (squared_parts hp (1,0)).2
      have h := hB 1
      nlinarith
    have hbd : 0 < (f (0,0)).re - (f (0,0)).im := positive_everywhere
      ((Complex.continuous_re.comp (hf.comp (continuous_id.prodMk continuous_const))).sub
        (Complex.continuous_im.comp (hf.comp (continuous_id.prodMk continuous_const)))) hbottom
      (show 0 < (f (1,0)).re - (f (1,0)).im by linarith) 0
    have hli0 : (f (0,0)).im < 0 := by
      have he := (squared_parts hp (0,0)).1
      have h := hL 0
      by_contra hh
      have hh' := le_of_not_gt hh
      nlinarith [sq_nonneg ((f (0,0)).re - (f (0,0)).im)]
    have hli1 : (f (0,1)).im < 0 := by
      have hh := positive_everywhere
        (Complex.continuous_im.comp (hf.comp (continuous_const.prodMk continuous_id))).neg
        (fun t => neg_ne_zero.mpr (hleft t)) (neg_pos.mpr hli0) 1
      change 0 < -(f (0,1)).im at hh
      linarith
    have hlr1 : (f (0,1)).re ≤ 0 := by
      have he := (squared_parts hp (0,1)).2
      have h := hT 0
      nlinarith
    have hts : (f (1,1)).re + (f (1,1)).im < 0 := by
      have hh := positive_everywhere
        (((Complex.continuous_re.comp (hf.comp (continuous_id.prodMk continuous_const))).add
          (Complex.continuous_im.comp (hf.comp (continuous_id.prodMk continuous_const)))).neg)
        (fun s => neg_ne_zero.mpr (htop s))
        (show 0 < -((f (0,1)).re + (f (0,1)).im) by linarith) 1
      change 0 < -((f (1,1)).re + (f (1,1)).im) at hh
      linarith
    have hri1 : 0 ≤ (f (1,1)).im := by
      have he := (squared_parts hp (1,1)).2
      have h := hT 1
      nlinarith
    linarith
  rcases lt_or_gt_of_ne (hright 0) with hneg | hpos
  · apply impossible (fun z => -f z) hf.neg
    · intro z; simpa only [neg_sq] using hp z
    · intro t; exact neg_ne_zero.mpr (hright t)
    · intro t; exact neg_ne_zero.mpr (hleft t)
    · intro s; change -((f (s,0)).re) - -((f (s,0)).im) ≠ 0
      intro he; apply hbottom s; linarith
    · intro s; change -((f (s,1)).re) + -((f (s,1)).im) ≠ 0
      intro he; apply htop s; linarith
    · simpa using neg_pos.mpr hneg
  · exact impossible f hf hp hright hleft hbottom htop hpos
public instance : LocallyPathConnectedSpace I :=
  (isQuotientMap_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).locallyPathConnectedSpace
public def toComplex (z : Square) : ℂ := (z.1 : ℝ) + (z.2 : ℝ) * Complex.I
lemma continuous_toComplex : Continuous toComplex := by unfold toComplex; fun_prop
lemma toComplex_re (z : Square) : (toComplex z).re = (z.1 : ℝ) := by simp [toComplex]
lemma toComplex_im (z : Square) : (toComplex z).im = (z.2 : ℝ) := by simp [toComplex]
lemma toComplex_injective : Function.Injective toComplex := by
  intro z w h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [toComplex_re, toComplex_im] at hr hi
  exact Prod.ext (Subtype.ext hr) (Subtype.ext hi)
theorem paths_cross {p q : I → Square} (hp : Continuous p) (hq : Continuous q)
    (hp0 : (p 0).1 = 0) (hp1 : (p 1).1 = 1)
    (hq0 : (q 0).2 = 1) (hq1 : (q 1).2 = 0) :
    ∃ s t, p s = q t := by
  let g : Square → ℂ := fun z => toComplex (p z.1) - toComplex (q z.2)
  have hg : Continuous g := (continuous_toComplex.comp (hp.comp continuous_fst)).sub
    (continuous_toComplex.comp (hq.comp continuous_snd))
  have hr (s t : I) : (g (s,t)).re = (p s).1 - (q t).1 := by
    simp [g, toComplex_re]
  have hi (s t : I) : (g (s,t)).im = (p s).2 - (q t).2 := by
    simp [g, toComplex_im]
  obtain ⟨⟨s,t⟩, hz⟩ := square_zero hg
    (fun t => by rw [hr, hp0]; simpa using (q t).1.property.1)
    (fun t => by rw [hr, hp1]; simpa using (q t).1.property.2)
    (fun s => by rw [hi, hq0]; simpa using (p s).2.property.2)
    (fun s => by rw [hi, hq1]; simpa using (p s).2.property.1)
  exact ⟨s, t, toComplex_injective (sub_eq_zero.mp hz)⟩
theorem connected_joinedIn_open {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {K V : Set X} (hK : IsPreconnected K)
    (hV : IsOpen V) (hKV : K ⊆ V) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    JoinedIn V x y := by
  let : PreconnectedSpace K := Subtype.preconnectedSpace hK
  let : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  let f : K → V := fun z => ⟨z.val, hKV z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hconn : IsPreconnected (range f) := isPreconnected_range hf
  have hmem : f ⟨y,hy⟩ ∈ connectedComponent (f ⟨x,hx⟩) :=
    hconn.subset_connectedComponent ⟨⟨x,hx⟩, rfl⟩ ⟨⟨y,hy⟩, rfl⟩
  rw [← pathComponent_eq_connectedComponent] at hmem
  obtain ⟨p⟩ := hmem
  exact ⟨p.map continuous_subtype_val, fun t => (p t).property⟩
theorem continuum_crosses_path {K : Set Square} (hK : IsPreconnected K)
    {a b : Square} (ha : a ∈ K) (hb : b ∈ K) (ha0 : a.1 = 0) (hb1 : b.1 = 1)
    {q : I → Square} (hq : Continuous q) (hq0 : (q 0).2 = 1) (hq1 : (q 1).2 = 0) :
    ∃ t, q t ∈ K := by
  by_contra hn
  have hKV : K ⊆ (range q)ᶜ := by
    rintro x hx ⟨t, rfl⟩
    exact hn ⟨t, hx⟩
  obtain ⟨p, hp⟩ := connected_joinedIn_open hK
    (isCompact_range hq).isClosed.isOpen_compl hKV ha hb
  obtain ⟨s,t,hst⟩ := paths_cross p.continuous hq
    (by simpa using ha0) (by simpa using hb1) hq0 hq1
  exact hp s ⟨t, hst.symm⟩
lemma clopen_neighborhood_of_component {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] (x : X) {U : Set X} (hU : IsOpen U)
    (hC : connectedComponent x ⊆ U) :
    ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W ⊆ U := by
  let S := {s : Set X // IsClopen s ∧ x ∈ s}
  have hnull : Disjoint Uᶜ (⋂ s : S, (s : Set X)) := by
    rw [← connectedComponent_eq_iInter_isClopen]
    exact disjoint_compl_left_iff_subset.mpr hC
  obtain ⟨T, hT⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun s : S => (s : Set X)) (fun s => s.property.1.isClosed) (disjoint_iff_inter_eq_empty.mp hnull)
  refine ⟨⋂ s ∈ T, (s : Set X), isClopen_biInter_finset (fun s _ => s.property.1),
    mem_iInter₂.mpr (fun s _ => s.property.2), ?_⟩
  exact disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr hT)
lemma clopen_separator_of_components {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hcomp : ∀ x ∈ A, connectedComponent x ⊆ Bᶜ) :
    ∃ W : Set X, IsClopen W ∧ A ⊆ W ∧ Disjoint W B := by
  classical
  have hh (x : A) : ∃ W : Set X, IsClopen W ∧ x.val ∈ W ∧ W ⊆ Bᶜ :=
    clopen_neighborhood_of_component x.val hB.isOpen_compl (hcomp x.val x.property)
  choose W hW hxW hWB using hh
  have hcover : A ⊆ ⋃ x : A, W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, hxW ⟨x,hx⟩⟩
  obtain ⟨T, hT⟩ := hA.isCompact.elim_finite_subcover W (fun x => (hW x).isOpen) hcover
  refine ⟨⋃ x ∈ T, W x, isClopen_biUnion_finset (fun x _ => hW x), hT, ?_⟩
  rw [disjoint_left]
  rintro z hz hzB
  obtain ⟨x, _, hx⟩ := mem_iUnion₂.mp hz
  exact hWB x hx hzB
theorem level_continuum {f : Square → ℝ} (hf : Continuous f) {c : ℝ}
    (hbottom : ∀ s, f (s,0) ≤ c) (htop : ∀ s, c ≤ f (s,1)) :
    ∃ C : Set Square, IsCompact C ∧ IsConnected C ∧
      (∀ z ∈ C, f z = c) ∧ (∃ z ∈ C, z.1 = 0) ∧ (∃ z ∈ C, z.1 = 1) := by
  classical
  let Z : Set Square := {z | f z = c}
  have hZ : IsClosed Z := isClosed_eq hf continuous_const
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
  let A : Set Z := {z | z.val.1 = 0}
  let B : Set Z := {z | z.val.1 = 1}
  have hA : IsClosed A := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hB : IsClosed B := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hex : ∃ x ∈ A, ∃ y ∈ B, y ∈ connectedComponent x := by
    by_contra hn
    have hc : ∀ x ∈ A, connectedComponent x ⊆ Bᶜ := by
      intro x hx y hy hyB
      exact hn ⟨x,hx,y,hyB,hy⟩
    obtain ⟨W,hW,hAW,hWB⟩ := clopen_separator_of_components hA hB hc
    let L : Set Square := {z | z.1 = 0}
    let R : Set Square := {z | z.1 = 1}
    have hL : IsClosed L := isClosed_eq continuous_fst continuous_const
    have hR : IsClosed R := isClosed_eq continuous_fst continuous_const
    let C0 : Set Square := Subtype.val '' W ∪ L
    let C1 : Set Square := Subtype.val '' Wᶜ ∪ R
    have hC0 : IsClosed C0 := (hZ.isClosedMap_subtype_val W hW.isClosed).union hL
    have hC1 : IsClosed C1 := (hZ.isClosedMap_subtype_val Wᶜ hW.compl.isClosed).union hR
    have hd : Disjoint C0 C1 := by
      rw [disjoint_left]
      intro z hz0 hz1
      rcases hz0 with ⟨w,hw,hwz⟩ | hzL
      · rcases hz1 with ⟨v,hv,hvz⟩ | hzR
        · have hvw : v = w := Subtype.ext (hvz.trans hwz.symm)
          exact hv (hvw.symm ▸ hw)
        · apply disjoint_left.mp hWB hw
          change w.val.1 = 1
          rw [hwz]
          exact hzR
      · rcases hz1 with ⟨v,hv,hvz⟩ | hzR
        · apply hv
          apply hAW
          change v.val.1 = 0
          rw [hvz]
          exact hzL
        · have hn01 : (0 : I) ≠ 1 := by norm_num
          exact hn01 ((show z.1 = 0 from hzL).symm.trans hzR)
    obtain ⟨v,hv0,hv1,hvr⟩ := exists_continuous_zero_one_of_isClosed hC0 hC1 hd
    let g : Square → ℂ := fun z => ((2 * v z - 1 : ℝ) : ℂ) +
      ((f z - c : ℝ) : ℂ) * Complex.I
    have hg : Continuous g := by unfold g; fun_prop
    have hr (z) : (g z).re = 2 * v z - 1 := by simp [g]
    have hi (z) : (g z).im = f z - c := by simp [g]
    obtain ⟨z,hgz⟩ := square_zero hg
      (fun t => by rw [hr, hv0 (show (0,t) ∈ C0 from Or.inr rfl)]; norm_num)
      (fun t => by rw [hr, hv1 (show (1,t) ∈ C1 from Or.inr rfl)]; norm_num)
      (fun s => by rw [hi]; linarith [hbottom s])
      (fun s => by rw [hi]; linarith [htop s])
    have hre := congrArg Complex.re hgz
    have him := congrArg Complex.im hgz
    rw [hr, Complex.zero_re] at hre
    rw [hi, Complex.zero_im] at him
    have hz : z ∈ Z := by change f z = c; linarith
    by_cases hw : (⟨z,hz⟩ : Z) ∈ W
    · have he := hv0 (show z ∈ C0 from Or.inl ⟨⟨z,hz⟩,hw,rfl⟩)
      change v z = 0 at he
      linarith
    · have he := hv1 (show z ∈ C1 from Or.inl ⟨⟨z,hz⟩,hw,rfl⟩)
      change v z = 1 at he
      linarith
  obtain ⟨x,hx,y,hy,hyx⟩ := hex
  refine ⟨Subtype.val '' connectedComponent x,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn, ?_, ?_, ?_⟩
  · rintro z ⟨w,hw,rfl⟩
    exact w.property
  · exact ⟨x.val, ⟨x,mem_connectedComponent,rfl⟩,hx⟩
  · exact ⟨y.val, ⟨y,hyx,rfl⟩,hy⟩
end CannonPlanar
namespace CannonRegularization
variable {X : Type*} [TopologicalSpace X]
public def FloodThresholds (f : X → ℝ) (A : Set X) (x : X) : Set ℝ :=
  {c | ∃ y ∈ A, ∃ p : Path x y, ∀ t, f (p t) ≤ c}
public def flood (f : X → ℝ) (A : Set X) (x : X) : ℝ :=
  sInf (FloodThresholds f A x)
lemma floodThresholds_bddBelow (f : X → ℝ) (A : Set X) (x : X) :
    BddBelow (FloodThresholds f A x) := by
  refine ⟨f x, ?_⟩
  rintro c ⟨y, hy, p, hp⟩
  simpa using hp 0
lemma floodThresholds_nonempty [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, f x ≤ B) (x : X) :
    (FloodThresholds f A x).Nonempty := by
  obtain ⟨y, hy⟩ := hA
  exact ⟨B, y, hy, PathConnectedSpace.somePath x y, fun t => hf _⟩
lemma le_flood [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, f x ≤ B) (x : X) : f x ≤ flood f A x := by
  apply le_csInf (floodThresholds_nonempty hA hf x)
  rintro c ⟨y, hy, p, hp⟩
  simpa using hp 0
lemma flood_le_of_path {f : X → ℝ} {A : Set X} {x y : X}
    (hy : y ∈ A) (p : Path x y) {B : ℝ} (hp : ∀ t, f (p t) ≤ B) :
    flood f A x ≤ B :=
  csInf_le (floodThresholds_bddBelow f A x) ⟨y, hy, p, hp⟩
lemma flood_eq_on_band [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, f x ≤ B) {x : X} (hx : x ∈ A) : flood f A x = f x := by
  apply le_antisymm _ (le_flood hA hf x)
  exact flood_le_of_path hx (Path.refl x) (by simp)
lemma flood_le_upper [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, f x ≤ B) (x : X) : flood f A x ≤ B := by
  obtain ⟨y, hy⟩ := hA
  exact flood_le_of_path hy (PathConnectedSpace.somePath x y) (fun t => hf _)
lemma flood_le_max [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, f x ≤ B) {x y : X} (p : Path x y) {M : ℝ}
    (hp : ∀ t, f (p t) ≤ M) : flood f A x ≤ max M (flood f A y) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have hcy : flood f A y < c := (le_max_right _ _).trans_lt hc
  obtain ⟨d, hd, hdc⟩ := (csInf_lt_iff (floodThresholds_bddBelow f A y)
    (floodThresholds_nonempty hA hf y)).mp hcy
  obtain ⟨z, hz, q, hq⟩ := hd
  apply flood_le_of_path hz (p.trans q)
  intro t
  have ht : (p.trans q) t ∈ range p ∪ range q := by
    rw [← Path.trans_range]
    exact mem_range_self t
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact (hp s).trans ((le_max_left _ _).trans hc.le)
  · rw [← hs]
    exact (hq s).trans hdc.le
theorem flood_path_variation [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, f x ≤ B) {x y : X} (p : Path x y) {m M : ℝ}
    (hp : ∀ t, f (p t) ∈ Icc m M) :
    |flood f A x - flood f A y| ≤ M - m := by
  have hxy := flood_le_max hA hf p (fun t => (hp t).2)
  have hyx := flood_le_max hA hf p.symm (fun t => (hp (unitInterval.symm t)).2)
  have hx : m ≤ flood f A x := by
    have : m ≤ f x := by simpa using (hp 0).1
    exact this.trans (le_flood hA hf x)
  have hy : m ≤ flood f A y := by
    have : m ≤ f y := by simpa using (hp 1).1
    exact this.trans (le_flood hA hf y)
  have hmM : m ≤ M := (hp 0).1.trans (hp 0).2
  rw [abs_le]
  constructor
  · rcases le_max_iff.mp hyx with h | h <;> linarith
  · rcases le_max_iff.mp hxy with h | h <;> linarith
theorem continuous_flood [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : Continuous f) (hfB : ∀ x, f x ≤ B) : Continuous (flood f A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hfn : {y | dist (f y) (f x) < ε / 4} ∈ 𝓝 x :=
    (Metric.tendsto_nhds.mp hf.continuousAt) (ε / 4) (by positivity)
  obtain ⟨S, ⟨hSn, hSc⟩, hSf⟩ := (path_connected_basis x).mem_iff.mp hfn
  filter_upwards [hSn] with y hy
  obtain ⟨p, hp⟩ := hSc.joinedIn x (mem_of_mem_nhds hSn) y hy
  have hosc := flood_path_variation hA hfB p (m := f x - ε / 4)
    (M := f x + ε / 4) (fun t => ?_)
  · rw [Real.dist_eq, abs_sub_comm]
    exact hosc.trans_lt (by linarith)
  · have hft := hSf (hp t)
    change dist (f (p t)) (f x) < ε / 4 at hft
    rw [Real.dist_eq, abs_sub_lt_iff] at hft
    constructor <;> linarith [hft.1, hft.2]
public def drain (f : X → ℝ) (A : Set X) (x : X) : ℝ :=
  -flood (fun z => -f z) A x
lemma drain_le [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, B ≤ f x) (x : X) : drain f A x ≤ f x := by
  have := le_flood (f := fun z => -f z) hA (B := -B) (by intro z; linarith [hf z]) x
  dsimp [drain]
  linarith
lemma drain_eq_on_band [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, B ≤ f x) {x : X} (hx : x ∈ A) : drain f A x = f x := by
  dsimp [drain]
  rw [flood_eq_on_band hA (B := -B) (by intro z; linarith [hf z]) hx]
  simp
lemma drain_lower [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, B ≤ f x) (x : X) : B ≤ drain f A x := by
  have := flood_le_upper (f := fun z => -f z) hA (B := -B) (by intro z; linarith [hf z]) x
  dsimp [drain]
  linarith
theorem continuous_drain [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : Continuous f) (hfB : ∀ x, B ≤ f x) : Continuous (drain f A) :=
  (continuous_flood hA (B := -B) hf.neg (by intro x; change -f x ≤ -B; linarith [hfB x])).neg
theorem drain_path_variation [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : ∀ x, B ≤ f x) {x y : X} (p : Path x y) {m M : ℝ}
    (hp : ∀ t, f (p t) ∈ Icc m M) :
    |drain f A x - drain f A y| ≤ M - m := by
  have h := flood_path_variation (f := fun z => -f z) hA (B := -B) (by intro z; linarith [hf z]) p
    (m := -M) (M := -m) (by intro t; constructor <;> linarith [(hp t).1, (hp t).2])
  simpa only [drain, neg_sub_neg, abs_sub_comm, neg_sub_neg] using h
public def pathMaximum (f : X → ℝ) {x y : X} (p : Path x y) : ℝ :=
  sSup (range (f ∘ p))
lemma pathMaximum_le_iff {f : X → ℝ} (hf : Continuous f) {x y : X}
    (p : Path x y) (c : ℝ) : pathMaximum f p ≤ c ↔ ∀ t, f (p t) ≤ c := by
  have hne : (range (f ∘ p)).Nonempty := range_nonempty _
  have hb : BddAbove (range (f ∘ p)) :=
    (isCompact_range (hf.comp p.continuous)).bddAbove
  exact csSup_le_iff hb hne |>.trans (by simp only [forall_mem_range, Function.comp_apply])
theorem flood_eq_inf_pathMaximum [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hf : Continuous f) (hfB : ∀ x, f x ≤ B) (x : X) :
    flood f A x = sInf {c | ∃ y ∈ A, ∃ p : Path x y, pathMaximum f p = c} := by
  let S : Set ℝ := {c | ∃ y ∈ A, ∃ p : Path x y, pathMaximum f p = c}
  have hSne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hA
    exact ⟨_, y, hy, PathConnectedSpace.somePath x y, rfl⟩
  have hSb : BddBelow S := by
    refine ⟨f x, ?_⟩
    rintro c ⟨y, hy, p, rfl⟩
    have h := (pathMaximum_le_iff hf p (pathMaximum f p)).mp le_rfl 0
    simpa using h
  apply le_antisymm
  · apply le_csInf hSne
    rintro c ⟨y, hy, p, rfl⟩
    exact flood_le_of_path hy p ((pathMaximum_le_iff hf p _).mp le_rfl)
  · apply le_csInf (floodThresholds_nonempty hA hfB x)
    rintro c ⟨y, hy, p, hp⟩
    exact (csInf_le hSb ⟨y, hy, p, rfl⟩).trans ((pathMaximum_le_iff hf p c).mpr hp)
public def pathPrefix {x y : X} (p : Path x y) (t : I) : Path x (p t) where
  toFun s := p (min s t)
  continuous_toFun := p.continuous.comp (continuous_id.min continuous_const)
  source' := by rw [min_eq_left (show (0 : I) ≤ t from t.property.1)]; exact p.source
  target' := by rw [min_eq_right (show t ≤ (1 : I) from t.property.2)]
public def suffix {x y : X} (p : Path x y) (t : I) : Path (p t) y where
  toFun s := p (max s t)
  continuous_toFun := p.continuous.comp (continuous_id.max continuous_const)
  source' := by rw [max_eq_right (show (0 : I) ≤ t from t.property.1)]
  target' := by rw [max_eq_left (show t ≤ (1 : I) from t.property.2)]; exact p.target
theorem flood_strict_side [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hfB : ∀ x, f x ≤ B) {x : X} {t : ℝ} (hxt : flood f A x < t) :
    ∃ y ∈ A, ∃ p : Path x y, ∀ s, flood f A (p s) < t := by
  obtain ⟨c, hc, hct⟩ := (csInf_lt_iff (floodThresholds_bddBelow f A x)
    (floodThresholds_nonempty hA hfB x)).mp hxt
  obtain ⟨y, hy, p, hp⟩ := hc
  refine ⟨y, hy, p, fun s => ?_⟩
  exact (flood_le_of_path hy (suffix p s) (fun u => hp (max u s))).trans_lt hct
theorem drain_strict_side [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hfB : ∀ x, B ≤ f x) {x : X} {t : ℝ} (hxt : t < drain f A x) :
    ∃ y ∈ A, ∃ p : Path x y, ∀ s, t < drain f A (p s) := by
  have hnegb : ∀ z, -f z ≤ -B := fun z => neg_le_neg (hfB z)
  have hneg : flood (fun z => -f z) A x < -t := by dsimp [drain] at hxt; linarith
  obtain ⟨y, hy, p, hp⟩ := flood_strict_side hA hnegb hneg
  refine ⟨y, hy, p, fun s => ?_⟩
  dsimp [drain]
  have := hp s
  linarith
lemma drain_min_le [PathConnectedSpace X]
    {f : X → ℝ} {A : Set X} (hA : A.Nonempty) {B : ℝ}
    (hfB : ∀ x, B ≤ f x) {x y : X} (p : Path x y) {m : ℝ}
    (hp : ∀ t, m ≤ f (p t)) : min m (drain f A y) ≤ drain f A x := by
  have h := flood_le_max (f := fun z => -f z) hA (B := -B)
    (fun z => neg_le_neg (hfB z)) p (M := -m) (fun t => neg_le_neg (hp t))
  rcases le_max_iff.mp h with h | h
  · exact (min_le_left _ _).trans (by dsimp [drain]; linarith)
  · exact (min_le_right _ _).trans (by dsimp [drain]; linarith)
lemma first_level_prefix {f : X → ℝ} (hf : Continuous f) {x y : X}
    (p : Path x y) {s : ℝ} (hx : s ≤ f x) (hy : f y ≤ s) :
    ∃ z : X, ∃ q : Path x z, f z = s ∧ ∀ t, s ≤ f (q t) := by
  let g : I → ℝ := f ∘ p
  have hg : Continuous g := hf.comp p.continuous
  have hgne : {t : I | g t = s}.Nonempty := by
    have hs : s ∈ Icc (g 1) (g 0) := by simpa [g] using And.intro hy hx
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hg hs
    exact ⟨t, ht⟩
  have hgc : IsCompact {t : I | g t = s} := (isClosed_eq hg continuous_const).isCompact
  obtain ⟨t₀, ht₀, hmin⟩ := hgc.exists_isMinOn hgne
    (continuous_subtype_val.continuousOn : ContinuousOn (fun t : I => (t : ℝ)) _)
  change g t₀ = s at ht₀
  have hbefore : ∀ u : I, u ≤ t₀ → s ≤ g u := by
    intro u hu
    by_contra hgus
    have hgus : g u < s := lt_of_not_ge hgus
    have huts : u < t₀ := lt_of_le_of_ne hu (by intro h; rw [h, ht₀] at hgus; exact lt_irrefl _ hgus)
    have hs : s ∈ Icc (g u) (g 0) := ⟨hgus.le, by simpa [g] using hx⟩
    obtain ⟨v, hv, hvs⟩ := intermediate_value_Icc'
      (show (0 : I) ≤ u from u.property.1) hg.continuousOn hs
    have htv : (t₀ : ℝ) ≤ v := hmin hvs
    have hvt : v < t₀ := hv.2.trans_lt huts
    exact (not_lt_of_ge htv) hvt
  refine ⟨p t₀, pathPrefix p t₀, ht₀, fun t => ?_⟩
  exact hbefore (min t t₀) (min_le_right _ _)
theorem regularized_low_side [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → ℝ} {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hAtop : ∀ z ∈ A, f z = 0) {x : X} {t : ℝ} (ht : 0 < t)
    (hxt : drain (flood f A) B x < t) :
    ∃ y ∈ A, ∃ p : Path x y, ∀ s, drain (flood f A) B (p s) < t := by
  let F := flood f A
  let H := drain F B
  have hF0 : ∀ z, 0 ≤ F z := fun z => (hf0 z).trans (le_flood hA hf1 z)
  have hHF : ∀ z, H z ≤ F z := drain_le hB hF0
  have hlow (z : X) (hz : F z < t) :
      ∃ y ∈ A, ∃ p : Path z y, ∀ s, H (p s) < t := by
    obtain ⟨y, hy, p, hp⟩ := flood_strict_side hA hf1 hz
    exact ⟨y, hy, p, fun s => (hHF _).trans_lt (hp s)⟩
  by_cases hxF : F x < t
  · exact hlow x hxF
  obtain ⟨s, hms, hst⟩ := exists_between (max_lt (show H x < t from hxt) ht)
  have hxs : H x < s := (le_max_left _ _).trans_lt hms
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hms
  have hAcopy := hA
  obtain ⟨y, hy⟩ := hAcopy
  have hFy : F y = 0 := (flood_eq_on_band hA hf1 hy).trans (hAtop y hy)
  obtain ⟨z, q, hzs, hq⟩ := first_level_prefix (continuous_flood hA hf hf1)
    (PathConnectedSpace.somePath x y) (hst.le.trans (le_of_not_gt hxF))
    (by dsimp [F] at hFy; linarith)
  have hqH : ∀ u, H (q u) < t := by
    intro u
    have hm := drain_min_le hB hF0 (pathPrefix q u) (m := s)
      (fun v => hq (min v u))
    change min s (H (q u)) ≤ H x at hm
    have hle : H (q u) ≤ H x := by
      rcases le_total s (H (q u)) with h | h
      · rw [min_eq_left h] at hm
        exact False.elim ((not_le_of_gt hxs) hm)
      · simpa only [min_eq_right h] using hm
    exact hle.trans_lt hxt
  obtain ⟨w, hw, p, hp⟩ := hlow z (by simpa only [F, hzs] using hst)
  refine ⟨w, hw, q.trans p, fun u => ?_⟩
  have hu : (q.trans p) u ∈ range q ∪ range p := by
    rw [← Path.trans_range]
    exact mem_range_self u
  rcases hu with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [← hv]; exact hqH v
  · rw [← hv]; exact hp v
end CannonRegularization
namespace CannonRegularization
variable {X : Type*} [TopologicalSpace X]
lemma path_bounds_of_pairwise {f : X → ℝ} (hf : Continuous f) {x y : X}
    (p : Path x y) {E : ℝ} (hE : ∀ s t, |f (p s)-f (p t)| ≤ E) :
    ∃ m M : ℝ, (∀ t, f (p t) ∈ Icc m M) ∧ M-m ≤ E := by
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set I).Nonempty)
    (hf.comp p.continuous).continuousOn
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set I).Nonempty)
    (hf.comp p.continuous).continuousOn
  refine ⟨f (p s),f (p t),fun q => ⟨hs (mem_univ q),ht (mem_univ q)⟩,?_⟩
  exact (le_abs_self _).trans (hE t s)
theorem flood_drain_path_osc [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (hfI : ∀ x, f x ∈ Icc 0 1)
    {x y : X} (p : Path x y) {E : ℝ}
    (hE : ∀ s t, |f (p s)-f (p t)| ≤ E) :
    |drain (flood f A) B x-drain (flood f A) B y| ≤ E := by
  obtain ⟨m,M,hp,hmM⟩ := path_bounds_of_pairwise hf p hE
  have hupper : ∀ x, f x ≤ 1 := fun x => (hfI x).2
  have hg := continuous_flood hA hf hupper
  have hpair : ∀ s t, |flood f A (p s)-flood f A (p t)| ≤ E := by
    intro s t
    apply (flood_path_variation hA hupper (p.subpath s t) (m := m) (M := M) ?_).trans hmM
    intro q
    exact hp _
  obtain ⟨m',M',hp',hwidth⟩ := path_bounds_of_pairwise hg p hpair
  apply (drain_path_variation hB (B := 0) ?_ p hp').trans hwidth
  intro z
  exact (hfI z).1.trans (le_flood hA hupper z)
end CannonRegularization
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.LiftPath ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
namespace CannonChart
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
public def liftPath (e : X → Y) (he : IsEmbedding e) {a b : X}
    (p : Path (e a) (e b)) (hp : ∀ t, p t ∈ range e) : Path a b where
  toFun := fun t => he.toHomeomorph.symm ⟨p t,hp t⟩
  continuous_toFun := he.toHomeomorph.symm.continuous.comp (p.continuous.subtype_mk hp)
  source' := by
    apply he.toHomeomorph.injective
    simp
  target' := by
    apply he.toHomeomorph.injective
    simp
lemma liftPath_apply (e : X → Y) (he : IsEmbedding e) {a b : X}
    (p : Path (e a) (e b)) (hp : ∀ t, p t ∈ range e) (t : unitInterval) :
    e (liftPath e he p hp t) = p t := by
  have hh := he.toHomeomorph.apply_symm_apply ⟨p t,hp t⟩
  exact congrArg Subtype.val hh
lemma lift_joinedIn (e : X → Y) (he : IsEmbedding e) {a b : X} {S : Set Y}
    (hS : S ⊆ range e) (hp : JoinedIn S (e a) (e b)) :
    JoinedIn (e ⁻¹' S) a b := by
  obtain ⟨p,hp⟩ := hp
  let hpr : ∀ t, p t ∈ range e := fun t => hS (hp t)
  refine ⟨liftPath e he p hpr,fun t => ?_⟩
  change e (liftPath e he p hpr t) ∈ S
  rw [liftPath_apply e he p hpr]
  exact hp t
end CannonChart
namespace CannonLevel
open CannonPlanar CannonRegularization
public instance : PathConnectedSpace Square :=
  pathConnectedSpace_iff_connectedSpace.mpr inferInstance
theorem regularized_values {f : Square → ℝ} {A B : Set Square}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hAf : ∀ z ∈ A, f z = 0) (hBf : ∀ z ∈ B, f z = 1) :
    (∀ z, drain (flood f A) B z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z ∈ A, drain (flood f A) B z = 0) ∧
    (∀ z ∈ B, drain (flood f A) B z = 1) := by
  have hF0 : ∀ z, 0 ≤ flood f A z := fun z => (hf0 z).trans (le_flood hA hf1 z)
  have hF1 := flood_le_upper hA hf1
  have hH0 := drain_lower hB hF0
  have hHF := drain_le hB hF0
  refine ⟨fun z => ⟨hH0 z, (hHF z).trans (hF1 z)⟩, ?_, ?_⟩
  · intro z hz
    apply le_antisymm _ (hH0 z)
    simpa [flood_eq_on_band hA hf1 hz, hAf z hz] using hHF z
  · intro z hz
    rw [drain_eq_on_band hB hF0 hz]
    apply le_antisymm (hF1 z)
    simpa [hBf z hz] using le_flood hA hf1 z
theorem separating_level {f : Square → ℝ} {A B : Set Square}
    (hA : IsPathConnected A) (hB : IsPathConnected B)
    (hAedge : ∀ s, (s,0) ∈ A) (hBedge : ∀ s, (s,1) ∈ B)
    (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hAf : ∀ z ∈ A, f z = 0) (hBf : ∀ z ∈ B, f z = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let H := drain (flood f A) B
    ∃ C : Set Square, IsCompact C ∧ IsConnected C ∧
      (∀ z ∈ C, H z = t) ∧ (∃ z ∈ C, z.1 = 0) ∧ (∃ z ∈ C, z.1 = 1) ∧
      (∀ {x y : Square} (p : Path x y), H x < t → t < H y →
        ∃ s, p s ∈ C) := by
  let F := flood f A
  let H := drain F B
  have hF0 : ∀ z, 0 ≤ F z := fun z => (hf0 z).trans (le_flood hA.nonempty hf1 z)
  have hFc : Continuous F := continuous_flood hA.nonempty hf hf1
  have hHc : Continuous H := continuous_drain hB.nonempty hFc hF0
  obtain ⟨hHr,hHA,hHB⟩ := regularized_values hA.nonempty hB.nonempty hf0 hf1 hAf hBf
  obtain ⟨C,hCc,hCn,hCH,⟨a,ha,ha0⟩,⟨b,hb,hb1⟩⟩ := level_continuum hHc
    (c := t) (fun s => by rw [show H (s,0) = 0 from hHA _ (hAedge s)]; exact ht0.le)
    (fun s => by rw [show H (s,1) = 1 from hHB _ (hBedge s)]; exact ht1.le)
  refine ⟨C,hCc,hCn,hCH,⟨a,ha,ha0⟩,⟨b,hb,hb1⟩,?_⟩
  intro x y p hx hy
  obtain ⟨u,hu,lo,hlo⟩ := regularized_low_side hA.nonempty hB.nonempty hf hf0 hf1 hAf ht0 hx
  obtain ⟨v,hv,hi,hhi⟩ := drain_strict_side hB.nonempty hF0 hy
  obtain ⟨qa,hqa⟩ := hA.joinedIn u hu (0,0) (hAedge 0)
  obtain ⟨qb,hqb⟩ := hB.joinedIn v hv (0,1) (hBedge 0)
  let low : Path x (0,0) := lo.trans qa
  let high : Path y (0,1) := hi.trans qb
  have hlow : ∀ s, H (low s) < t := by
    intro s
    have hs : low s ∈ range lo ∪ range qa := by rw [← Path.trans_range]; exact mem_range_self s
    rcases hs with ⟨r,hr⟩ | ⟨r,hr⟩
    · rw [← hr]; exact hlo r
    · rw [← hr, show H (qa r) = 0 from hHA _ (hqa r)]; exact ht0
  have hhigh : ∀ s, t < H (high s) := by
    intro s
    have hs : high s ∈ range hi ∪ range qb := by rw [← Path.trans_range]; exact mem_range_self s
    rcases hs with ⟨r,hr⟩ | ⟨r,hr⟩
    · rw [← hr]; exact hhi r
    · rw [← hr, show H (qb r) = 1 from hHB _ (hqb r)]; exact ht1
  let q := high.symm.trans (p.symm.trans low)
  obtain ⟨s,hs⟩ := continuum_crosses_path hCn.isPreconnected ha hb ha0 hb1 q.continuous
    (by simp [q]) (by simp [q])
  have hqs : q s ∈ range high.symm ∪ (range p.symm ∪ range low) := by
    rw [← Path.trans_range, ← Path.trans_range]
    exact mem_range_self s
  rcases hqs with ⟨r,hr⟩ | ⟨r,hr⟩ | ⟨r,hr⟩
  · have ht := hhigh (unitInterval.symm r)
    have he := hCH _ hs
    change H (high.symm r) > t at ht
    rw [hr,he] at ht
    exact False.elim (lt_irrefl _ ht)
  · exact ⟨unitInterval.symm r, hr.symm ▸ hs⟩
  · have ht := hlow r
    rw [hr,hCH _ hs] at ht
    exact False.elim (lt_irrefl _ ht)
lemma slab_pathConnected {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IsPathConnected {z : Square | a ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ b} := by
  let e : Square → ℝ × ℝ := Prod.map Subtype.val Subtype.val
  have he : Topology.IsInducing e := Topology.IsInducing.subtypeVal.prodMap
    Topology.IsInducing.subtypeVal
  rw [he.isPathConnected_iff]
  have himage : e '' {z : Square | a ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ b} =
      Icc ((0 : ℝ),a) (1,b) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w.1.property.1,hw.1⟩,⟨w.1.property.2,hw.2⟩⟩
    · intro hz
      refine ⟨(⟨z.1,hz.1.1,hz.2.1⟩,⟨z.2,ha.trans hz.1.2,hz.2.2.trans hb⟩), ?_, rfl⟩
      exact ⟨hz.1.2,hz.2.2⟩
  rw [himage]
  exact (convex_Icc _ _).isPathConnected ⟨(0,a),⟨le_rfl,⟨zero_le_one,hab⟩⟩⟩
public def topBand : Set Square := {z | (z.2 : ℝ) ≤ 1 / 3}
public def bottomBand : Set Square := {z | 2 / 3 ≤ (z.2 : ℝ)}
public def centralRectangle : Set Square := {z | (z.2 : ℝ) ∈ Icc (1 / 3) (2 / 3)}
lemma topBand_pathConnected : IsPathConnected topBand := by
  convert slab_pathConnected (a := 0) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num) using 1
  ext z
  exact ⟨fun hz => ⟨z.2.property.1,hz⟩,fun hz => hz.2⟩
lemma bottomBand_pathConnected : IsPathConnected bottomBand := by
  convert slab_pathConnected (a := 2 / 3) (b := 1) (by norm_num) (by norm_num) (by norm_num) using 1
  ext z
  exact ⟨fun hz => ⟨hz,z.2.property.2⟩,fun hz => hz.1⟩
theorem rectangle_separating_level {f : Square → ℝ}
    (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hAf : ∀ z ∈ topBand, f z = 0) (hBf : ∀ z ∈ bottomBand, f z = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let H := drain (flood f topBand) bottomBand
    ∃ C : Set Square, IsCompact C ∧ IsConnected C ∧ C ⊆ centralRectangle ∧
      (∀ z ∈ C, H z = t) ∧ (∃ z ∈ C, z.1 = 0) ∧ (∃ z ∈ C, z.1 = 1) ∧
      (∀ {x y : Square} (p : Path x y), H x < t → t < H y → ∃ s, p s ∈ C) := by
  obtain ⟨C,hCc,hCn,hCH,hCl,hCr,hCs⟩ := separating_level topBand_pathConnected bottomBand_pathConnected
    (by intro s; change (0 : ℝ) ≤ 1 / 3; norm_num)
    (by intro s; change (2 : ℝ) / 3 ≤ 1; norm_num)
    hf hf0 hf1 hAf hBf ht0 ht1
  refine ⟨C,hCc,hCn,?_,hCH,hCl,hCr,hCs⟩
  obtain ⟨_,hHA,hHB⟩ := regularized_values topBand_pathConnected.nonempty
    bottomBand_pathConnected.nonempty hf0 hf1 hAf hBf
  intro z hz
  constructor
  · by_contra h
    have he := hHA z (show z ∈ topBand from (lt_of_not_ge h).le)
    rw [hCH z hz] at he
    exact (ne_of_gt ht0) he
  · by_contra h
    have he := hHB z (show z ∈ bottomBand from (lt_of_not_ge h).le)
    rw [hCH z hz] at he
    exact (ne_of_lt ht1) he
end CannonLevel
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Hat ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
namespace CannonGrid
public def hat (x y : ℝ) : ℝ := max 0 (1 - max |x| (max |y| |x-y|))
lemma hat_nonneg (x y : ℝ) : 0 ≤ hat x y := le_max_left ..
lemma continuous_hat : Continuous (fun p : ℝ × ℝ => hat p.1 p.2) := by
  exact continuous_const.max (continuous_const.sub
    (continuous_fst.abs.max (continuous_snd.abs.max (continuous_fst.sub continuous_snd).abs)))
lemma hat_ne_zero {x y : ℝ} (h : hat x y ≠ 0) : |x| < 1 ∧ |y| < 1 := by
  have hh : 0 < hat x y := lt_of_le_of_ne (hat_nonneg x y) h.symm
  rw [hat, lt_max_iff] at hh
  have ht : max |x| (max |y| |x-y|) < 1 := by rcases hh with hh | hh <;> linarith
  exact ⟨(le_max_left ..).trans_lt ht, ((le_max_left ..).trans (le_max_right ..)).trans_lt ht⟩
lemma hat_zero_of_one_le_abs_left {x y : ℝ} (h : 1 ≤ |x|) : hat x y = 0 := by
  by_contra hn
  exact (not_lt_of_ge h) (hat_ne_zero hn).1
lemma hat_zero_of_one_le_abs_right {x y : ℝ} (h : 1 ≤ |y|) : hat x y = 0 := by
  by_contra hn
  exact (not_lt_of_ge h) (hat_ne_zero hn).2
lemma hat_neg (x y : ℝ) : hat (-x) (-y) = hat x y := by
  simp only [hat, abs_neg]
  congr 3
  rw [show -x - -y = -(x-y) by ring, abs_neg]
lemma hat_on_square {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    hat x y = 1-max x y := by
  have ha : |x-y| ≤ max x y := abs_le.mpr ⟨by
    have := le_max_right x y
    linarith [hx.1], by
    have := le_max_left x y
    linarith [hy.1]⟩
  have he : max |x| (max |y| |x-y|) = max x y := by
    rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    apply le_antisymm
    · exact max_le (le_max_left ..) (max_le (le_max_right ..) ha)
    · exact max_le (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
  rw [hat, he, max_eq_right]
  exact sub_nonneg.mpr (max_le hx.2 hy.2)
lemma hat_on_square_right {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    hat (x-1) y = max 0 (x-y) := by
  have hx' : x-1 ≤ 0 := by linarith [hx.2]
  have hxy : x-1-y ≤ 0 := by linarith [hx.2,hy.1]
  have hm : max (-(x-1)) (max y (-(x-1-y))) = -(x-1-y) := by
    have h₁ : y ≤ -(x-1-y) := by linarith [hx.2]
    rw [max_eq_right h₁, max_eq_right (by linarith [hy.1])]
  simp only [hat, abs_of_nonpos hx', abs_of_nonneg hy.1, abs_of_nonpos hxy, hm]
  congr 1
  ring
lemma hat_comm (x y : ℝ) : hat x y = hat y x := by
  unfold hat
  rw [abs_sub_comm x y, max_left_comm |x| |y|]
lemma hat_on_square_top {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    hat x (y-1) = max 0 (y-x) := by
  rw [hat_comm]
  exact hat_on_square_right hy hx
lemma hat_on_square_diag {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    hat (x-1) (y-1) = min x y := by
  rw [show x-1 = -(1-x) by ring, show y-1 = -(1-y) by ring, hat_neg]
  rw [hat_on_square ⟨by linarith [hx.2],by linarith [hx.1]⟩
    ⟨by linarith [hy.2],by linarith [hy.1]⟩]
  by_cases h : x ≤ y
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · have hh := le_of_not_ge h
    rw [min_eq_right hh, max_eq_right (by linarith)]
    ring
lemma four_hats {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    hat x y + hat x (y-1) + (hat (x-1) y + hat (x-1) (y-1)) = 1 := by
  rw [hat_on_square hx hy, hat_on_square_right hx hy,
    hat_on_square_top hx hy, hat_on_square_diag hx hy]
  by_cases h : x ≤ y
  · rw [max_eq_right h, min_eq_left h, max_eq_right (by linarith : 0 ≤ y-x),
      max_eq_left (by linarith : x-y ≤ 0)]
    ring
  · have hh := le_of_not_ge h
    rw [max_eq_left hh, min_eq_right hh, max_eq_left (by linarith : y-x ≤ 0),
      max_eq_right (by linarith : 0 ≤ x-y)]
    ring
lemma grid_cell {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc 0 (N:ℝ)) :
    ∃ k : ℕ, k < N ∧ (k:ℝ) ≤ x ∧ x ≤ k+1 := by
  by_cases h : x < N
  · exact ⟨Nat.floor x, (Nat.floor_lt hx.1).mpr h, Nat.floor_le hx.1,
      (Nat.lt_floor_add_one x).le⟩
  · have hxN : x = N := le_antisymm hx.2 (le_of_not_gt h)
    refine ⟨N-1, by omega, ?_, ?_⟩
    all_goals rw [hxN, Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
lemma nat_eq_or_succ_of_abs_lt {k i : ℕ} {x : ℝ}
    (hx : (k:ℝ) ≤ x ∧ x ≤ k+1) (hi : |x-i| < 1) : i = k ∨ i = k+1 := by
  have hi' := abs_lt.mp hi
  by_contra h
  push Not at h
  have hcases : i+1 ≤ k ∨ k+2 ≤ i := by omega
  rcases hcases with h | h
  · have hh : (i:ℝ)+1 ≤ k := by exact_mod_cast h
    linarith [hx.1,hi'.2]
  · have hh : (k:ℝ)+2 ≤ i := by exact_mod_cast h
    linarith [hx.2,hi'.1]
lemma sum_two {ι : Type*} [Fintype ι] (f : ι → ℝ) (i j : ι) (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → f k = 0) : (∑ k, f k) = f i + f j := by
  classical
  have he : ∑ k ∈ ({i,j} : Finset ι), f k = ∑ k, f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    exact h k (fun he => hk (by simp [he])) (fun he => hk (by simp [he]))
  rw [← he]
  simp [hij]
theorem grid_partition {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : x ∈ Icc 0 (N:ℝ)) (hy : y ∈ Icc 0 (N:ℝ)) :
    (∑ i : Fin (N+1), ∑ j : Fin (N+1), hat (x-i) (y-j)) = 1 := by
  obtain ⟨k,hk,hkx⟩ := grid_cell hN hx
  obtain ⟨l,hl,hly⟩ := grid_cell hN hy
  let k₀ : Fin (N+1) := ⟨k,by omega⟩
  let k₁ : Fin (N+1) := ⟨k+1,by omega⟩
  let l₀ : Fin (N+1) := ⟨l,by omega⟩
  let l₁ : Fin (N+1) := ⟨l+1,by omega⟩
  have hkne : k₀ ≠ k₁ := by intro h; have := congrArg Fin.val h; dsimp [k₀,k₁] at this; omega
  have hlne : l₀ ≠ l₁ := by intro h; have := congrArg Fin.val h; dsimp [l₀,l₁] at this; omega
  have hrow : ∀ i : Fin (N+1), i ≠ k₀ → i ≠ k₁ → ∀ j : Fin (N+1),
      hat (x-i) (y-j) = 0 := by
    intro i hi₀ hi₁ j
    by_contra hh
    rcases nat_eq_or_succ_of_abs_lt hkx (hat_ne_zero hh).1 with hh | hh
    · exact hi₀ (Fin.ext hh)
    · exact hi₁ (Fin.ext hh)
  have hcol : ∀ j : Fin (N+1), j ≠ l₀ → j ≠ l₁ → ∀ i : Fin (N+1),
      hat (x-i) (y-j) = 0 := by
    intro j hj₀ hj₁ i
    by_contra hh
    rcases nat_eq_or_succ_of_abs_lt hly (hat_ne_zero hh).2 with hh | hh
    · exact hj₀ (Fin.ext hh)
    · exact hj₁ (Fin.ext hh)
  rw [sum_two _ k₀ k₁ hkne (by intro i hi₀ hi₁; simp [hrow i hi₀ hi₁])]
  rw [sum_two _ l₀ l₁ hlne (by intro j hj₀ hj₁; exact hcol j hj₀ hj₁ k₀)]
  rw [sum_two _ l₀ l₁ hlne (by intro j hj₀ hj₁; exact hcol j hj₀ hj₁ k₁)]
  change hat (x-(k:ℝ)) (y-(l:ℝ)) + hat (x-k) (y-(l+1:ℕ)) +
    (hat (x-(k+1:ℕ)) (y-l) + hat (x-(k+1:ℕ)) (y-(l+1:ℕ))) = 1
  simp only [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  exact four_hats ⟨by linarith [hkx.1],by linarith [hkx.2]⟩
    ⟨by linarith [hly.1],by linarith [hly.2]⟩
end CannonGrid
namespace CannonGrid
open unitInterval
public abbrev Square := I × I
public abbrev Index (N : ℕ) := Fin (N+1) × Fin (N+1)
public def vertex (N : ℕ) (hN : 0 < N) (i : Index N) : Square :=
  (⟨(i.1:ℝ)/N, ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.1.isLt)⟩⟩,
   ⟨(i.2:ℝ)/N, ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.2.isLt)⟩⟩)
public def weight (N : ℕ) (z : Square) (i : Index N) : ℝ :=
  hat (N*(z.1:ℝ)-i.1) (N*(z.2:ℝ)-i.2)
public def interpolate (N : ℕ) (hN : 0 < N) (f : Square → ℝ) (z : Square) : ℝ :=
  ∑ i : Index N, weight N z i * f (vertex N hN i)
lemma weight_nonneg (N : ℕ) (z : Square) (i : Index N) : 0 ≤ weight N z i :=
  hat_nonneg ..
lemma weight_partition (N : ℕ) (hN : 0 < N) (z : Square) :
    (∑ i : Index N, weight N z i) = 1 := by
  rw [Fintype.sum_prod_type]
  apply grid_partition hN
  · exact ⟨mul_nonneg (Nat.cast_nonneg _) z.1.property.1,
      by simpa using mul_le_mul_of_nonneg_left z.1.property.2 (Nat.cast_nonneg N : (0:ℝ) ≤ N)⟩
  · exact ⟨mul_nonneg (Nat.cast_nonneg _) z.2.property.1,
      by simpa using mul_le_mul_of_nonneg_left z.2.property.2 (Nat.cast_nonneg N : (0:ℝ) ≤ N)⟩
lemma continuous_weight (N : ℕ) (i : Index N) : Continuous (fun z : Square => weight N z i) := by
  unfold weight
  exact continuous_hat.comp (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
      continuous_const).prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
theorem continuous_interpolate (N : ℕ) (hN : 0 < N) (f : Square → ℝ) :
    Continuous (interpolate N hN f) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_weight N i).mul continuous_const
lemma interpolate_bounds_of_support (N : ℕ) (hN : 0 < N) (f : Square → ℝ)
    (z : Square) (a b : ℝ)
    (hf : ∀ i, weight N z i ≠ 0 → f (vertex N hN i) ∈ Icc a b) :
    interpolate N hN f z ∈ Icc a b := by
  constructor
  · calc
      a = (∑ i : Index N, weight N z i)*a := by rw [weight_partition N hN z,one_mul]
      _ = ∑ i : Index N, weight N z i*a := Finset.sum_mul ..
      _ ≤ interpolate N hN f z := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : weight N z i = 0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (hf i hi).1 (weight_nonneg ..)
  · calc
      interpolate N hN f z ≤ ∑ i : Index N, weight N z i*b := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : weight N z i = 0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (hf i hi).2 (weight_nonneg ..)
      _ = (∑ i : Index N, weight N z i)*b := (Finset.sum_mul ..).symm
      _ = b := by rw [weight_partition N hN z,one_mul]
lemma interpolate_bounds (N : ℕ) (hN : 0 < N) (f : Square → ℝ)
    (hf : ∀ z, f z ∈ Icc 0 1) (z : Square) :
    interpolate N hN f z ∈ Icc 0 1 :=
  interpolate_bounds_of_support N hN f z 0 1 (fun _ _ => hf _)
lemma interpolate_eq_of_support (N : ℕ) (hN : 0 < N) (f : Square → ℝ)
    (z : Square) (c : ℝ) (hf : ∀ i, weight N z i ≠ 0 → f (vertex N hN i) = c) :
    interpolate N hN f z = c := by
  have hh := interpolate_bounds_of_support N hN f z c c (by intro i hi; simp [hf i hi])
  exact le_antisymm hh.2 hh.1
lemma support_below {N : ℕ} {z : Square} {i : Index N} {k : ℕ}
    (hz : N*(z.2:ℝ) ≤ k) (hi : weight N z i ≠ 0) : i.2.val ≤ k := by
  have hh := (abs_lt.mp (hat_ne_zero hi).2).1
  have hr : (i.2.val:ℝ) < (k:ℝ)+1 := by linarith
  have hn : i.2.val < k+1 := by exact_mod_cast hr
  omega
lemma support_above {N : ℕ} {z : Square} {i : Index N} {k : ℕ}
    (hz : (k:ℝ) ≤ N*(z.2:ℝ)) (hi : weight N z i ≠ 0) : k ≤ i.2.val := by
  have hh := (abs_lt.mp (hat_ne_zero hi).2).2
  have hr : (k:ℝ) < (i.2.val:ℝ)+1 := by linarith
  have hn : k < i.2.val+1 := by exact_mod_cast hr
  omega
theorem interpolate_const_below (N : ℕ) (hN : 0 < N) (f : Square → ℝ)
    (c : ℝ) (k : ℕ) (hf : ∀ i, i.2.val ≤ k → f (vertex N hN i) = c)
    (z : Square) (hz : N*(z.2:ℝ) ≤ k) : interpolate N hN f z = c := by
  apply interpolate_eq_of_support
  intro i hi
  exact hf i (support_below hz hi)
theorem interpolate_const_above (N : ℕ) (hN : 0 < N) (f : Square → ℝ)
    (c : ℝ) (k : ℕ) (hf : ∀ i, k ≤ i.2.val → f (vertex N hN i) = c)
    (z : Square) (hz : (k:ℝ) ≤ N*(z.2:ℝ)) : interpolate N hN f z = c := by
  apply interpolate_eq_of_support
  intro i hi
  exact hf i (support_above hz hi)
theorem interpolate_preserves_bands (n : ℕ) (hn : 0 < n) (f : Square → ℝ)
    (hT : ∀ z, (z.2:ℝ) ≤ 1/3 → f z = 0)
    (hB : ∀ z, 2/3 ≤ (z.2:ℝ) → f z = 1) :
    (∀ z : Square, (z.2:ℝ) ≤ 1/3 → interpolate (3*n) (by omega) f z = 0) ∧
    (∀ z : Square, 2/3 ≤ (z.2:ℝ) → interpolate (3*n) (by omega) f z = 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hden : (0:ℝ) < (3*n:ℕ) := by positivity
  constructor
  · intro z hz
    apply interpolate_const_below (3*n) (by omega) f 0 n
    · intro i hi
      apply hT
      change (i.2.val:ℝ)/(3*n:ℕ) ≤ 1/3
      apply (div_le_iff₀ hden).mpr
      have hh : (i.2.val:ℝ) ≤ n := by exact_mod_cast hi
      push_cast
      nlinarith
    · push_cast
      nlinarith
  · intro z hz
    apply interpolate_const_above (3*n) (by omega) f 1 (2*n)
    · intro i hi
      apply hB
      change 2/3 ≤ (i.2.val:ℝ)/(3*n:ℕ)
      apply (le_div_iff₀ hden).mpr
      have hh : ((2*n:ℕ):ℝ) ≤ i.2.val := by exact_mod_cast hi
      push_cast at hh ⊢
      nlinarith
    · push_cast
      nlinarith
theorem support_dist {N : ℕ} (hN : 0 < N) {z : Square} {i : Index N}
    (hi : weight N z i ≠ 0) : dist z (vertex N hN i) < 1/(N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hx := (hat_ne_zero hi).1
  have hy := (hat_ne_zero hi).2
  rw [Prod.dist_eq, max_lt_iff]
  change |(z.1:ℝ)-(i.1.val:ℝ)/N| < 1/(N:ℝ) ∧
    |(z.2:ℝ)-(i.2.val:ℝ)/N| < 1/(N:ℝ)
  have helper : ∀ a b : ℝ, |(N:ℝ)*a-b| < 1 → |a-b/N| < 1/(N:ℝ) := by
    intro a b h
    rw [show a-b/N = ((N:ℝ)*a-b)/N by field_simp, abs_div,
      abs_of_pos hn, div_lt_div_iff_of_pos_right hn]
    exact h
  exact ⟨helper _ _ hx, helper _ _ hy⟩
end CannonGrid
namespace CannonGrid
lemma one_le_abs_nat_sub {i j : ℕ} (h : i ≠ j) : (1:ℝ) ≤ |(i:ℝ)-j| := by
  rcases lt_or_gt_of_ne h with hh | hh
  · have hr : (i:ℝ)+1 ≤ j := by exact_mod_cast hh
    have := neg_le_abs ((i:ℝ)-j)
    linarith
  · have hr : (j:ℝ)+1 ≤ i := by exact_mod_cast hh
    have := le_abs_self ((i:ℝ)-j)
    linarith
lemma weight_vertex (N : ℕ) (hN : 0 < N) (i j : Index N) :
    weight N (vertex N hN i) j = if i = j then 1 else 0 := by
  classical
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hx : (N:ℝ)*((i.1.val:ℝ)/N) = i.1.val := by field_simp
  have hy : (N:ℝ)*((i.2.val:ℝ)/N) = i.2.val := by field_simp
  change hat ((N:ℝ)*((i.1.val:ℝ)/N)-j.1.val)
    ((N:ℝ)*((i.2.val:ℝ)/N)-j.2.val) = _
  rw [hx,hy]
  by_cases hij : i = j
  · subst j
    simp [hat]
  · rw [if_neg hij]
    by_cases h₁ : i.1.val = j.1.val
    · have h₂ : i.2.val ≠ j.2.val := by
        intro h₂
        exact hij (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
      exact hat_zero_of_one_le_abs_right (one_le_abs_nat_sub h₂)
    · exact hat_zero_of_one_le_abs_left (one_le_abs_nat_sub h₁)
theorem interpolate_vertex (N : ℕ) (hN : 0 < N) (f : Square → ℝ) (i : Index N) :
    interpolate N hN f (vertex N hN i) = f (vertex N hN i) := by
  classical
  simp [interpolate,weight_vertex]
theorem interpolate_variation (N : ℕ) (hN : 0 < N) (f : Square → ℝ)
    (z w : Square) (E : ℝ)
    (hf : ∀ i j, weight N z i ≠ 0 → weight N w j ≠ 0 →
      |f (vertex N hN i)-f (vertex N hN j)| ≤ E) :
    |interpolate N hN f z-interpolate N hN f w| ≤ E := by
  have hi : ∀ i, weight N z i ≠ 0 → f (vertex N hN i) ∈
      Set.Icc (interpolate N hN f w-E) (interpolate N hN f w+E) := by
    intro i hi
    have hh := interpolate_bounds_of_support N hN f w
      (f (vertex N hN i)-E) (f (vertex N hN i)+E) (by
        intro j hj
        have hb := abs_sub_le_iff.mp (hf i j hi hj)
        constructor <;> linarith [hb.1,hb.2])
    constructor <;> linarith [hh.1,hh.2]
  have hh := interpolate_bounds_of_support N hN f z _ _ hi
  exact abs_sub_le_iff.mpr ⟨by linarith [hh.2],by linarith [hh.1]⟩
theorem exists_metric_mesh {X : Type*} [PseudoMetricSpace X] (e : Square → X)
    (he : Continuous e) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∃ hn : 0 < n, ∀ z : Square, ∀ i : Index (3*n),
      weight (3*n) z i ≠ 0 → dist (e z) (e (vertex (3*n) (by omega) i)) < r := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous he) r hr
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m+1,by omega,?_⟩
  intro z i hi
  apply hcont
  have hs := support_dist (by omega : 0 < 3*(m+1)) hi
  apply hs.trans
  apply lt_of_le_of_lt _ hm
  have hh : (0:ℝ) < m+1 := by positivity
  push_cast
  apply one_div_le_one_div_of_le hh
  nlinarith
end CannonGrid
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.LocalOscillation ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
namespace CannonScalarLocal
open CannonGrid CannonCells CannonRegularization CannonChart
variable {X ι : Type*} [MetricSpace X] [Fintype ι]
local instance : LocallyPathConnectedSpace unitInterval :=
  (isQuotientMap_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).locallyPathConnectedSpace
local instance : PathConnectedSpace Square :=
  pathConnectedSpace_iff_connectedSpace.mpr inferInstance
theorem local_oscillation
    (e : Square → X) (he : Topology.IsEmbedding e)
    (L J r : ℝ) (hL : 1 ≤ L) (hJ : 0 < J) (hr : 0 < r)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (x : X) (hchart : Metric.ball x (L*(L*J+1)*r) ⊆ range e)
    (q : ι → X) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (raw : Square → ℝ) (hrawI : ∀ z, raw z ∈ Icc 0 1)
    (hraw : ∀ a b : Square, ∀ p : Path a b,
      |raw a-raw b| ≤ cost (fun i => e ⁻¹' Metric.ball (q i) (2*r)) ρ (range p))
    (N : ℕ) (hN : 0 < N)
    (hmesh : ∀ z : Square, ∀ i : Index N, weight N z i ≠ 0 →
      dist (e z) (e (vertex N hN i)) < r)
    (T B : Set Square) (hT : T.Nonempty) (hB : B.Nonempty)
    (a b : Square) (ha : dist x (e a) ≤ J*r) (hb : dist x (e b) ≤ J*r) :
    |drain (flood (interpolate N hN raw) T) B a -
      drain (flood (interpolate N hN raw) T) B b| ≤
      ∑ i ∈ Finset.univ.filter (fun i => dist (q i) x ≤ (L*(L*J+1)+3)*r), ρ i := by
  classical
  have hLp : 0 < L := by linarith
  have hinner : 0 < L*J+1 := by positivity
  have hrad : L*(J*r) ≤ L*(L*J+1)*r := by
    have hj : J ≤ L*J := le_mul_of_one_le_left hJ.le hL
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show J ≤ L*J+1 by linarith) hLp.le) hr.le
    simpa only [mul_assoc] using hh
  have hsmall : {z : X | dist x z < L*(J*r)} ⊆ range e := by
    intro z hz
    apply hchart
    rw [Metric.mem_ball,dist_comm]
    exact hz.trans_le hrad
  obtain ⟨p,hp⟩ := lift_joinedIn e he hsmall (hpaths x (e a) (e b) (J*r)
    (mul_pos hJ hr) ha hb)
  apply flood_drain_path_osc (continuous_interpolate N hN raw) hT hB
    (fun z => interpolate_bounds N hN raw hrawI z) p
  intro s t
  apply interpolate_variation
  intro i j hi hj
  have hvi : dist x (e (vertex N hN i)) ≤ (L*J+1)*r := by
    have hd := dist_triangle x (e (p s)) (e (vertex N hN i))
    have hh := hp s
    change dist x (e (p s)) < L*(J*r) at hh
    have hm := hmesh (p s) i hi
    nlinarith
  have hvj : dist x (e (vertex N hN j)) ≤ (L*J+1)*r := by
    have hd := dist_triangle x (e (p t)) (e (vertex N hN j))
    have hh := hp t
    change dist x (e (p t)) < L*(J*r) at hh
    have hm := hmesh (p t) j hj
    nlinarith
  have hlarge : {z : X | dist x z < L*((L*J+1)*r)} ⊆ range e := by
    intro z hz
    apply hchart
    simpa only [Set.mem_ofPred_eq,Metric.mem_ball,dist_comm,mul_assoc] using hz
  obtain ⟨p',hp'⟩ := lift_joinedIn e he hlarge
    (hpaths x _ _ ((L*J+1)*r) (mul_pos hinner hr) hvi hvj)
  apply (hraw _ _ p').trans
  unfold cost
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨z,⟨u,rfl⟩,hcell⟩ := (mem_indices _ _ k).mp hk
    have hh := hp' u
    change dist x (e (p' u)) < L*((L*J+1)*r) at hh
    change dist (e (p' u)) (q k) < 2*r at hcell
    have ht := dist_triangle (q k) (e (p' u)) x
    rw [dist_comm (q k) (e (p' u)),dist_comm (e (p' u)) x] at ht
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    nlinarith
  · intro k _ _
    exact hρ k
end CannonScalarLocal
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.RawFunction ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
namespace CannonApprox
open CannonGrid CannonRegularization CannonLevel CannonCells CannonBands
variable {ι : Type*} [Fintype ι]
local instance : PathConnectedSpace (Strip height (1 / 3) (2 / 3)) :=
  strip_pathConnected _ _ (by norm_num) (by norm_num) (by norm_num)
public def rawFunction (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ) : CannonGrid.Square → ℝ :=
  rawExtended height (1/3) (2/3) C ρ
public def Admissible (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ) : Prop :=
  ∀ u : Strip height (1/3) (2/3), height u.val = 1/3 →
    ∀ v : Strip height (1/3) (2/3), height v.val = 2/3 →
      ∀ p : Path u v, 1 ≤ cost (fun i => Subtype.val ⁻¹' C i) ρ (range p)
theorem rawFunction_properties (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hcross : Admissible C ρ) :
    (∀ z, rawFunction C ρ z ∈ Icc 0 1) ∧
    (∀ z ∈ topBand, rawFunction C ρ z = 0) ∧
    (∀ z ∈ bottomBand, rawFunction C ρ z = 1) ∧
    (∀ u v, ∀ p : Path u v, |rawFunction C ρ u-rawFunction C ρ v| ≤ cost C ρ (range p)) := by
  exact rawExtended_properties height (by unfold height; fun_prop) (1/3) (2/3) (by norm_num) C ρ hρ
    (strip_top_nonempty _ _ (by norm_num) (by norm_num) (by norm_num)) hcross
public def initial (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ) (n : ℕ) (hn : 0 < n) :
    CannonGrid.Square → ℝ := interpolate (3*n) (by omega) (rawFunction C ρ)
public def scalar (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ) (n : ℕ) (hn : 0 < n) :
    CannonGrid.Square → ℝ := drain (flood (initial C ρ n hn) topBand) bottomBand
lemma initial_properties (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hcross : Admissible C ρ) (n : ℕ) (hn : 0 < n) :
    Continuous (initial C ρ n hn) ∧ (∀ z, initial C ρ n hn z ∈ Icc 0 1) ∧
    (∀ z ∈ topBand, initial C ρ n hn z = 0) ∧
    (∀ z ∈ bottomBand, initial C ρ n hn z = 1) := by
  obtain ⟨hrange,htop,hbottom,_⟩ := rawFunction_properties C ρ hρ hcross
  have hbands := interpolate_preserves_bands n hn (rawFunction C ρ) htop hbottom
  exact ⟨continuous_interpolate _ _ _, interpolate_bounds _ _ _ hrange,hbands⟩
theorem scalar_properties (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hcross : Admissible C ρ) (n : ℕ) (hn : 0 < n) :
    Continuous (scalar C ρ n hn) ∧ (∀ z, scalar C ρ n hn z ∈ Icc 0 1) ∧
    (∀ z ∈ topBand, scalar C ρ n hn z = 0) ∧
    (∀ z ∈ bottomBand, scalar C ρ n hn z = 1) := by
  obtain ⟨hf,hfI,hT,hB⟩ := initial_properties C ρ hρ hcross n hn
  have hF := continuous_flood topBand_pathConnected.nonempty hf (fun z => (hfI z).2)
  have hFk : ∀ z, 0 ≤ flood (initial C ρ n hn) topBand z := fun z =>
    (hfI z).1.trans (le_flood topBand_pathConnected.nonempty (fun w => (hfI w).2) z)
  exact ⟨continuous_drain bottomBand_pathConnected.nonempty hF hFk,
    regularized_values topBand_pathConnected.nonempty bottomBand_pathConnected.nonempty
      (fun z => (hfI z).1) (fun z => (hfI z).2) hT hB⟩
theorem scalar_level (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hcross : Admissible C ρ) (n : ℕ) (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ A : Set CannonGrid.Square, IsCompact A ∧ IsConnected A ∧ A ⊆ centralRectangle ∧
      (∀ z ∈ A, scalar C ρ n hn z = t) ∧ (∃ z ∈ A, z.1 = 0) ∧ (∃ z ∈ A, z.1 = 1) ∧
      (∀ {x y : CannonGrid.Square} (p : Path x y), scalar C ρ n hn x < t →
        t < scalar C ρ n hn y → ∃ s, p s ∈ A) := by
  obtain ⟨hf,hfI,hT,hB⟩ := initial_properties C ρ hρ hcross n hn
  exact rectangle_separating_level hf (fun z => (hfI z).1) (fun z => (hfI z).2) hT hB ht.1 ht.2
theorem exists_mesh {X : Type*} [MetricSpace X] (e : CannonGrid.Square → X)
    (he : Continuous e) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∃ hn : 0 < n, ∀ z : CannonGrid.Square, ∀ i : Index (3*n),
      weight (3*n) z i ≠ 0 → dist (e z) (e (vertex (3*n) (by omega) i)) < r :=
  exists_metric_mesh e he hr
theorem scalar_local_oscillation {X : Type*} [MetricSpace X]
    (e : CannonGrid.Square → X) (he : Topology.IsEmbedding e)
    (L J r : ℝ) (hL : 1 ≤ L) (hJ : 0 < J) (hr : 0 < r)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (x : X) (hchart : Metric.ball x (L*(L*J+1)*r) ⊆ range e)
    (q : ι → X) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hcross : Admissible (fun i => e ⁻¹' Metric.ball (q i) (2*r)) ρ)
    (n : ℕ) (hn : 0 < n)
    (hmesh : ∀ z : CannonGrid.Square, ∀ i : Index (3*n), weight (3*n) z i ≠ 0 →
      dist (e z) (e (vertex (3*n) (by omega) i)) < r)
    (a b : CannonGrid.Square) (ha : dist x (e a) ≤ J*r) (hb : dist x (e b) ≤ J*r) :
    let C := fun i => e ⁻¹' Metric.ball (q i) (2*r)
    |scalar C ρ n hn a-scalar C ρ n hn b| ≤
      ∑ i ∈ Finset.univ.filter (fun i => dist (q i) x ≤ (L*(L*J+1)+3)*r), ρ i := by
  let C := fun i => e ⁻¹' Metric.ball (q i) (2*r)
  obtain ⟨hrawI,_,_,hraw⟩ := rawFunction_properties C ρ hρ hcross
  exact CannonScalarLocal.local_oscillation e he L J r hL hJ hr hpaths x hchart q ρ hρ
    (rawFunction C ρ) hrawI hraw (3*n) (by omega) hmesh topBand bottomBand
    topBand_pathConnected.nonempty bottomBand_pathConnected.nonempty a b ha hb
end CannonApprox
namespace CannonRectangle
open CannonGrid CannonCells CannonBands
public abbrev Middle := Strip height (1/3) (2/3)
public def normalize (z : Middle) : CannonGrid.Square :=
  (z.val.1, ⟨3*(z.val.2:ℝ)-1, by
    have hz := z.property
    change (z.val.2:ℝ) ∈ Icc (1/3:ℝ) (2/3) at hz
    constructor <;> linarith [hz.1,hz.2]⟩)
lemma continuous_normalize : Continuous normalize := by
  unfold normalize
  fun_prop
lemma normalize_injective : Function.Injective normalize := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · simpa only [normalize] using congrArg Prod.fst h
  · apply Subtype.ext
    have hh := congrArg (fun z : CannonGrid.Square => (z.2:ℝ)) h
    change 3*(x.val.2:ℝ)-1 = 3*(y.val.2:ℝ)-1 at hh
    linarith
public def leftRight : Set (Set CannonGrid.Square) :=
  {A | ∃ u v : Middle, u.val.1 = 0 ∧ v.val.1 = 1 ∧
    ∃ p : Path u v, A = Subtype.val '' range p}
public def topBottom : Set (Set CannonGrid.Square) :=
  {A | ∃ u v : Middle, height u.val = 1/3 ∧ height v.val = 2/3 ∧
    ∃ p : Path u v, A = Subtype.val '' range p}
lemma leftRight_nonempty : leftRight.Nonempty := by
  let u : Middle := ⟨(0,⟨1/2,by norm_num⟩),by norm_num [height]⟩
  let v : Middle := ⟨(1,⟨1/2,by norm_num⟩),by norm_num [height]⟩
  let : PathConnectedSpace Middle := strip_pathConnected _ _ (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Subtype.val '' range (PathConnectedSpace.somePath u v),
    u,v,rfl,rfl,PathConnectedSpace.somePath u v,rfl⟩
lemma leftRight_members_nonempty (A : Set CannonGrid.Square) (hA : A ∈ leftRight) :
    A.Nonempty := by
  obtain ⟨u,v,_,_,p,rfl⟩ := hA
  exact ⟨(p 0).val,⟨p 0,⟨0,rfl⟩,rfl⟩⟩
lemma crossings_intersect (A : Set CannonGrid.Square) (hA : A ∈ leftRight)
    (B : Set CannonGrid.Square) (hB : B ∈ topBottom) : (A ∩ B).Nonempty := by
  obtain ⟨u,v,hu,hv,p,rfl⟩ := hA
  obtain ⟨w,z,hw,hz,q,rfl⟩ := hB
  have hp0 : (normalize (p 0)).1 = 0 := by simpa [normalize] using hu
  have hp1 : (normalize (p 1)).1 = 1 := by simpa [normalize] using hv
  have hq0 : (normalize (q.symm 0)).2 = 1 := by
    apply Subtype.ext
    change 3*((q.symm 0).val.2:ℝ)-1 = 1
    simpa only [Path.source] using show 3*(z.val.2:ℝ)-1 = 1 by
      change (z.val.2:ℝ) = 2/3 at hz
      linarith
  have hq1 : (normalize (q.symm 1)).2 = 0 := by
    apply Subtype.ext
    change 3*((q.symm 1).val.2:ℝ)-1 = 0
    simpa only [Path.target] using show 3*(w.val.2:ℝ)-1 = 0 by
      change (w.val.2:ℝ) = 1/3 at hw
      linarith
  obtain ⟨s,t,hst⟩ := CannonPlanar.paths_cross
    (continuous_normalize.comp p.continuous) (continuous_normalize.comp q.symm.continuous)
    hp0 hp1 hq0 hq1
  have he := normalize_injective hst
  refine ⟨(p s).val,⟨p s,⟨s,rfl⟩,rfl⟩,?_⟩
  refine ⟨q.symm t,?_,congrArg Subtype.val he.symm⟩
  exact (q.symm_range ▸ mem_range_self t)
theorem exists_dual_weights {ι : Type*} [Fintype ι]
    (C : ι → Set CannonGrid.Square) (hcover : ∀ x, ∃ i, x ∈ C i) :
    0 < modulus C leftRight ∧ ∃ ρ : ι → ℝ, (∀ i, 0 ≤ ρ i) ∧
      CannonApprox.Admissible C ρ ∧ (∑ i, (ρ i)^2) = (modulus C leftRight)⁻¹ := by
  obtain ⟨hpos,_⟩ := modulus_minimum C hcover leftRight_nonempty leftRight_members_nonempty
  obtain ⟨ρ,hρ,he⟩ := transverse_weights C hcover leftRight_nonempty
    leftRight_members_nonempty crossings_intersect
  obtain ⟨hn,hadm⟩ := (admissible_iff C topBottom ρ).mp hρ
  refine ⟨hpos,ρ,hn,?_,?_⟩
  · intro u hu v hv p
    rw [cost_preimage_image]
    exact hadm _ ⟨u,v,hu,hv,p,rfl⟩
  · simpa only [EuclideanSpace.real_norm_sq_eq] using he
end CannonRectangle
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.Plane ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
namespace CannonCharts
public abbrev Plane := ℝ × ℝ
public abbrev SphereTwo := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
public def box (r : ℝ) : Set Plane := closedBall 0 r
public def openBox (r : ℝ) : Set Plane := ball 0 r
lemma box_coords (r : ℝ) (z : Plane) :
    z ∈ box r ↔ |z.1| ≤ r ∧ |z.2| ≤ r := by
  simp [box, mem_closedBall, Prod.norm_def, Real.norm_eq_abs]
lemma openBox_coords (r : ℝ) (z : Plane) :
    z ∈ openBox r ↔ |z.1| < r ∧ |z.2| < r := by
  simp [openBox, mem_ball, Prod.norm_def, Real.norm_eq_abs]
theorem sphere_planar_chart (p : SphereTwo) :
    ∃ e : Plane → SphereTwo, IsOpenEmbedding e ∧ p ∈ range e := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let s := stereographic' 2 (-p)
  let h : Plane ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Homeomorph.finTwoArrow.symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.symm
  let e : Plane → SphereTwo := s.symm ∘ h
  have hs : IsOpenEmbedding (s.symm : EuclideanSpace ℝ (Fin 2) → SphereTwo) :=
    s.symm.isOpenEmbedding (by simp [s])
  refine ⟨e,hs.comp h.isOpenEmbedding,?_⟩
  have hp : p ∈ s.source := by
    simp only [s, stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact ne_neg_of_mem_unit_sphere ℝ p
  refine ⟨h.symm (s p),?_⟩
  dsimp [e]
  rw [h.apply_symm_apply]
  exact s.left_inv hp
theorem planar_chart {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ SphereTwo) (p : X) :
    ∃ e : Plane → X, IsOpenEmbedding e ∧ p ∈ range e := by
  obtain ⟨e,he,z,hz⟩ := sphere_planar_chart (φ p)
  refine ⟨φ.symm ∘ e,φ.symm.isOpenEmbedding.comp he,z,?_⟩
  simp only [Function.comp_apply,hz,φ.symm_apply_apply]
theorem small_planar_chart {X : Type*} [MetricSpace X] (φ : X ≃ₜ SphereTwo)
    (p : X) (d : ℝ) (hd : 0 < d) :
    ∃ e : Plane → X, IsOpenEmbedding e ∧ e 0 = p ∧
      e '' box 8 ⊆ ball p (d/3) ∧ diam (e '' box 8) < d := by
  obtain ⟨e,he,c,hc⟩ := planar_chart φ p
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp he.continuous.continuousAt
    (d/3) (by positivity)
  let r : ℝ := δ/16
  have hr : 0 < r := by dsimp [r]; positivity
  let h : Plane ≃ₜ Plane :=
    (Homeomorph.smul (α := Plane) (Units.mk0 r hr.ne')).trans (Homeomorph.addLeft c)
  have hh (z : Plane) : h z = c+r • z := rfl
  let f : Plane → X := e ∘ h
  have hf (z : Plane) (hz : z ∈ box 8) : f z ∈ ball p (d/3) := by
    have hz' : ‖z‖ ≤ 8 := by simpa [box] using hz
    have hdist : dist (h z) c < δ := by
      rw [hh, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc
        r*‖z‖ ≤ r*8 := mul_le_mul_of_nonneg_left hz' hr.le
        _ < δ := by dsimp [r]; linarith
    simpa [f,hc] using hcont hdist
  refine ⟨f,he.comp h.isOpenEmbedding,?_,by rintro _ ⟨z,hz,rfl⟩; exact hf z hz,?_⟩
  · simp [f,hh,hc]
  · have hsub : f '' box 8 ⊆ closedBall p (d/3) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ball_subset_closedBall (hf z hz)
    calc
      diam (f '' box 8) ≤ diam (closedBall p (d/3)) := diam_mono hsub isBounded_closedBall
      _ ≤ 2*(d/3) := diam_closedBall (by positivity)
      _ < d := by linarith
theorem finite_small_charts {X : Type*} [MetricSpace X] [CompactSpace X]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d) :
    ∃ (J : Finset X) (e : J → Plane → X),
      (∀ j, IsOpenEmbedding (e j)) ∧
      (∀ j, diam (e j '' box 8) < d) ∧
      ∀ x : X, ∃ j, x ∈ e j '' openBox 1 := by
  classical
  choose e he hp hball hdiam using fun p : X => small_planar_chart φ p d hd
  have hopen (p : X) : IsOpen (e p '' openBox 1) := (he p).isOpenMap _ isOpen_ball
  have hcover : (univ : Set X) ⊆ ⋃ p : X, e p '' openBox 1 := by
    intro x _
    exact mem_iUnion.mpr ⟨x,0,by simp [openBox],hp x⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  refine ⟨T,fun j => e j.val,fun j => he j.val,fun j => hdiam j.val,?_⟩
  intro x
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  exact ⟨⟨p,hp⟩,hx⟩
end CannonCharts
open Set Topology unitInterval
namespace CannonCharts
theorem first_exit {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsClosed K) (p : I → X) (hp : Continuous p)
    (hzero : p 0 ∈ interior K) (hone : p 1 ∉ K) :
    ∃ b : I, 0 < b ∧ p b ∈ frontier K ∧ ∀ t ≤ b, p t ∈ K := by
  let S : Set I := {t | p t ∉ interior K}
  have hS : IsCompact S := (isOpen_interior.preimage hp).isClosed_compl.isCompact
  have hSn : S.Nonempty := ⟨1,fun h => hone (interior_subset h)⟩
  obtain ⟨b,hb,hmin⟩ := hS.exists_isMinOn hSn continuous_id.continuousOn
  have hbpos : 0 < b := lt_of_le_of_ne zero_le (by
    intro heq
    exact hb (heq ▸ hzero))
  have hlt (t : I) (ht : t < b) : p t ∈ K := by
    have ht' : p t ∈ interior K := by
      by_contra hn
      exact (not_lt_of_ge (hmin hn)) ht
    exact interior_subset ht'
  have hpreclosed : IsClosed (p ⁻¹' K) := hK.preimage hp
  have hsub : Iic b ⊆ p ⁻¹' K := by
    rw [← closure_Iio' (show (Iio b).Nonempty from ⟨0,hbpos⟩)]
    exact hpreclosed.closure_subset_iff.mpr hlt
  refine ⟨b,hbpos,?_,fun t ht => hsub ht⟩
  rw [frontier, hK.closure_eq]
  exact ⟨hsub (mem_Iic.mpr le_rfl),hb⟩
theorem continuous_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : IsEmbedding e) (p : I → Y) (hp : Continuous p)
    (hmem : ∀ t, p t ∈ range e) :
    ∃ q : I → X, Continuous q ∧ ∀ t, e (q t) = p t := by
  choose q hq using hmem
  refine ⟨q,?_,hq⟩
  apply he.isInducing.continuous_iff.mpr
  convert hp using 1
  exact funext hq
end CannonCharts
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Beltrami.SideOrientation ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
open Set Topology unitInterval
namespace CannonCharts
open unitInterval
public def sideOrientation : Fin 4 → Plane ≃ₜ Plane :=
  ![Homeomorph.refl Plane,
    (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ),
    Homeomorph.prodComm ℝ ℝ,
    (Homeomorph.prodComm ℝ ℝ).trans
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))]
lemma norm_sideOrientation (j : Fin 4) (z : Plane) : ‖sideOrientation j z‖ = ‖z‖ := by
  fin_cases j <;> simp [sideOrientation, Prod.norm_def, max_comm]
lemma side_at_frontier {z : Plane} (hz : ‖z‖ = 2) :
    ∃ j : Fin 4, (sideOrientation j z).1 = 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_iff] at hz
  rcases hz with ⟨hx,_⟩ | ⟨hy,_⟩
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp hx with hx | hx
    · exact ⟨0,by simpa [sideOrientation] using hx⟩
    · exact ⟨1,by simpa [sideOrientation] using (neg_eq_iff_eq_neg.mpr hx)⟩
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp hy with hy | hy
    · exact ⟨2,by simpa [sideOrientation] using hy⟩
    · exact ⟨3,by simpa [sideOrientation] using (neg_eq_iff_eq_neg.mpr hy)⟩
theorem box_exit_coordinates {X : Type*} [MetricSpace X]
    (e : Plane → X) (he : IsOpenEmbedding e) (p : I → X) (hp : Continuous p)
    (hzero : p 0 ∈ e '' openBox 1) (hone : p 1 ∉ e '' box 2) :
    ∃ q : I → Plane, Continuous q ∧ q 0 ∈ openBox 1 ∧
      (∀ t, q t ∈ box 2) ∧ ‖q 1‖ = 2 ∧ range (e ∘ q) ⊆ range p := by
  have hopen : IsOpen (e '' openBox 2) := he.isOpenMap _ isOpen_ball
  have hinside : e '' openBox 2 ⊆ interior (e '' box 2) :=
    hopen.subset_interior_iff.mpr (image_mono ball_subset_closedBall)
  have hstart : p 0 ∈ interior (e '' box 2) := by
    apply hinside
    apply image_mono (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2)) hzero
  obtain ⟨b,hb,hfront,hbefore⟩ := first_exit
    ((isCompact_closedBall (0:Plane) 2).image he.continuous).isClosed p hp hstart hone
  let P : Path (p 0) (p 1) := ⟨⟨p,hp⟩,rfl,rfl⟩
  let Q := P.subpath 0 b
  have hQ (t : I) : Q t ∈ e '' box 2 := by
    have ht : Q t ∈ range Q := mem_range_self t
    rw [Path.range_subpath_of_le _ _ _ zero_le] at ht
    obtain ⟨s,hs,hst⟩ := ht
    rw [← hst]
    exact hbefore s hs.2
  obtain ⟨q,hq,heq⟩ := continuous_lift he.isEmbedding Q Q.continuous
    (fun t => image_subset_range _ _ (hQ t))
  have hqmem (t : I) : q t ∈ box 2 := by
    obtain ⟨z,hz,hezt⟩ := hQ t
    exact (he.injective (hezt.trans (heq t).symm)) ▸ hz
  have hqzero : q 0 ∈ openBox 1 := by
    obtain ⟨z,hz,hez⟩ := hzero
    have hq0 : e (q 0) = p 0 := (heq 0).trans Q.source
    exact (he.injective (hez.trans hq0.symm)) ▸ hz
  refine ⟨q,hq,hqzero,hqmem,?_,?_⟩
  · have hle : ‖q 1‖ ≤ 2 := by simpa [box] using hqmem 1
    apply le_antisymm hle
    by_contra hn
    have hlt : q 1 ∈ openBox 2 := by simpa [openBox] using lt_of_not_ge hn
    have hbad := hinside (mem_image_of_mem e hlt)
    have hq1 : e (q 1) = p b := (heq 1).trans Q.target
    rw [hq1] at hbad
    exact hfront.2 hbad
  · rintro _ ⟨t,rfl⟩
    change e (q t) ∈ range p
    rw [heq]
    have ht : Q t ∈ range Q := mem_range_self t
    rw [Path.range_subpath_of_le _ _ _ zero_le] at ht
    exact image_subset_range _ _ ht
theorem chart_strip_crossing {X : Type*} [MetricSpace X]
    (e : Plane → X) (he : IsOpenEmbedding e) (p : I → X) (hp : Continuous p)
    (hzero : p 0 ∈ e '' openBox 1) (hone : p 1 ∉ e '' box 2) :
    ∃ (j : Fin 4) (q : I → Plane), Continuous q ∧
      (q 0).1 = 1 ∧ (q 1).1 = 2 ∧
      (∀ t, (q t).1 ∈ Icc 1 2 ∧ |(q t).2| ≤ 2) ∧
      range (e ∘ (sideOrientation j).symm ∘ q) ⊆ range p := by
  obtain ⟨q,hq,hqzero,hqmem,hqone,hsub⟩ := box_exit_coordinates e he p hp hzero hone
  obtain ⟨j,hj⟩ := side_at_frontier hqone
  let f : I → Plane := sideOrientation j ∘ q
  have hf : Continuous f := (sideOrientation j).continuous.comp hq
  have hfzero : (f 0).1 ≤ 1 := by
    have hn : ‖f 0‖ < 1 := by
      simpa [f, norm_sideOrientation, openBox] using hqzero
    have hx : |(f 0).1| < 1 := (max_lt_iff.mp (by simpa [Prod.norm_def] using hn)).1
    exact (le_abs_self _).trans hx.le
  obtain ⟨a,b,hab,ha,hb,hbetween⟩ := CannonAnnular.radial_subinterval
    (fun t => (f t).1) hf.fst 1 2 (by norm_num) hfzero (le_of_eq hj.symm)
  let P : Path (f 0) (f 1) := ⟨⟨f,hf⟩,rfl,rfl⟩
  let Q := P.subpath a b
  refine ⟨j,Q,Q.continuous,?_,?_,?_,?_⟩
  · rw [Q.source]
    exact ha
  · rw [Q.target]
    exact hb
  · intro t
    have ht : Q t ∈ range Q := mem_range_self t
    rw [Path.range_subpath_of_le _ _ _ hab.le] at ht
    obtain ⟨s,hs,hst⟩ := ht
    rw [← hst]
    refine ⟨hbetween s hs,?_⟩
    have hn : ‖f s‖ ≤ 2 := by simpa [f, norm_sideOrientation, box] using hqmem s
    change |(f s).2| ≤ 2
    exact (max_le_iff.mp (by simpa [Prod.norm_def] using hn)).2
  · rintro _ ⟨t,rfl⟩
    have ht : Q t ∈ range Q := mem_range_self t
    rw [Path.range_subpath_of_le _ _ _ hab.le] at ht
    obtain ⟨s,_,hs⟩ := ht
    change e ((sideOrientation j).symm (Q t)) ∈ range p
    rw [← hs]
    change e ((sideOrientation j).symm (sideOrientation j (q s))) ∈ range p
    rw [Homeomorph.symm_apply_apply]
    exact hsub (mem_range_self s)
end CannonCharts
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.StripCrossing ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
open Set Topology unitInterval
namespace CannonCharts
open unitInterval
public def StripCrossing (q : I → Plane) : Prop :=
  Continuous q ∧ (q 0).1 = 1 ∧ (q 1).1 = 2 ∧
    ∀ t, (q t).1 ∈ Icc 1 2 ∧ |(q t).2| ≤ 2
public def stripFamily {X : Type*} (e : Plane → X) : Set (Set X) :=
  {A | ∃ q : I → Plane, StripCrossing q ∧ A = range (e ∘ q)}
public def largeFamily {X : Type*} [MetricSpace X] (d : ℝ) : Set (Set X) :=
  {A | ∃ p : I → X, Continuous p ∧ A = range p ∧ d ≤ diam A}
lemma stripFamily_nonempty {X : Type*} (e : Plane → X) : (stripFamily e).Nonempty := by
  let q : I → Plane := fun t => (1+(t:ℝ),0)
  refine ⟨range (e ∘ q),q,?_,rfl⟩
  refine ⟨by fun_prop,by norm_num [q],by norm_num [q],?_⟩
  intro t
  change (1+(t:ℝ)) ∈ Icc 1 2 ∧ |(0:ℝ)| ≤ 2
  constructor
  · constructor <;> nlinarith [t.property.1,t.property.2]
  · norm_num
lemma stripFamily_member_nonempty {X : Type*} {e : Plane → X} {A : Set X}
    (hA : A ∈ stripFamily e) : A.Nonempty := by
  obtain ⟨q,_,rfl⟩ := hA
  exact range_nonempty _
theorem finite_strip_localization {X : Type*} [MetricSpace X] [CompactSpace X]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d) :
    ∃ (J : Finset X) (e : (J × Fin 4) → Plane → X),
      J.Nonempty ∧ (∀ j, IsOpenEmbedding (e j)) ∧
      (∀ j, diam (e j '' box 8) < d) ∧
      ∀ A ∈ largeFamily (X := X) d,
        ∃ j, ∃ B ∈ stripFamily (e j), B ⊆ A := by
  classical
  obtain ⟨J,e,he,hdiam,hcover⟩ := finite_small_charts φ d hd
  obtain ⟨z,hz⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  obtain ⟨j,hj⟩ := hcover (φ.symm ⟨z,hz⟩)
  have hJ : J.Nonempty := ⟨j.val,j.property⟩
  let f : (J × Fin 4) → Plane → X := fun j => e j.1 ∘ (sideOrientation j.2).symm
  have hbox (j : Fin 4) : (sideOrientation j).symm '' box 8 = box 8 := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have hn := norm_sideOrientation j ((sideOrientation j).symm z)
      rw [Homeomorph.apply_symm_apply] at hn
      simpa only [box, mem_closedBall, dist_zero_right, ← hn] using hz
    · intro z hz
      refine ⟨sideOrientation j z,?_,(sideOrientation j).symm_apply_apply z⟩
      simpa only [box,mem_closedBall,dist_zero_right,norm_sideOrientation] using hz
  refine ⟨J,f,hJ,fun j => (he j.1).comp (sideOrientation j.2).symm.isOpenEmbedding,?_,?_⟩
  · intro j
    rw [show f j '' box 8 = e j.1 '' box 8 by dsimp [f]; rw [image_comp,hbox]]
    exact hdiam j.1
  · rintro A ⟨p,hp,rfl,hmacro⟩
    obtain ⟨j,hj⟩ := hcover (p 0)
    have hout : ∃ t : I, p t ∉ e j '' box 8 := by
      by_contra hn
      push Not at hn
      have hrange : range p ⊆ e j '' box 8 := by rintro _ ⟨t,rfl⟩; exact hn t
      have hle := diam_mono hrange
        ((isCompact_closedBall (0:Plane) 8).image (he j).continuous).isBounded
      exact (not_lt_of_ge (hmacro.trans hle)) (hdiam j)
    obtain ⟨b,hb⟩ := hout
    let P : Path (p 0) (p 1) := ⟨⟨p,hp⟩,rfl,rfl⟩
    let Q := P.subpath 0 b
    have hzero : Q 0 ∈ e j '' openBox 1 := by rw [Q.source]; exact hj
    have hone : Q 1 ∉ e j '' box 2 := by
      rw [Q.target]
      intro h
      apply hb
      exact image_mono (closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 8)) h
    obtain ⟨k,q,hq,hq0,hq1,hqmem,hsub⟩ :=
      chart_strip_crossing (e j) (he j) Q Q.continuous hzero hone
    refine ⟨(j,k),range (f (j,k) ∘ q),⟨q,⟨hq,hq0,hq1,hqmem⟩,rfl⟩,?_⟩
    apply hsub.trans
    rw [Path.range_subpath_of_le _ _ _ zero_le]
    exact image_subset_range _ _
end CannonCharts
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.ModulusEnergy ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
open Set Topology unitInterval
namespace CannonCells
open CannonDuality Set Filter
variable {X ι J : Type*} [Fintype ι] [Fintype J]
lemma modulus_le_energy (C : ι → Set X) (F : Set (Set X)) (w : Weights ι)
    (hw : Admissible (familyVectors C F : Set (Weights ι)) w) :
    modulus C F ≤ ‖w‖^2 := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro a ⟨v,_,rfl⟩
    exact sq_nonneg _
  · exact ⟨w,hw,rfl⟩
theorem modulus_le_card_mul_sum (C : ι → Set X)
    (hC : ∀ x, ∃ i, x ∈ C i) (F : Set (Set X)) (H : J → Set (Set X))
    (hH : ∀ j, (H j).Nonempty) (hHn : ∀ j A, A ∈ H j → A.Nonempty)
    (hsub : ∀ A ∈ F, ∃ j, ∃ B ∈ H j, B ⊆ A) :
    modulus C F ≤ Fintype.card J * ∑ j, modulus C (H j) := by
  classical
  choose w hw hwe using fun j => (modulus_minimum C hC (hH j) (hHn j)).2
  have hwp (j : J) : Nonnegative (w j) := (hw j).1
  let W : Weights ι := ∑ j, w j
  have hW : Admissible (familyVectors C F : Set (Weights ι)) W := by
    rw [admissible_iff]
    have hpoint (i : ι) : W i = ∑ j, w j i := by simp [W]
    have hnon : Nonnegative W := by
      intro i
      rw [hpoint]
      exact Finset.sum_nonneg (fun j _ => hwp j i)
    refine ⟨hnon,?_⟩
    intro A hA
    obtain ⟨j,B,hB,hBA⟩ := hsub A hA
    have hwj := (admissible_iff C (H j) (w j)).mp (hw j)
    calc
      1 ≤ ∑ i ∈ indices C B, w j i := hwj.2 B hB
      _ ≤ ∑ i ∈ indices C A, w j i := Finset.sum_le_sum_of_subset_of_nonneg
        (indices_mono C hBA) (fun i _ _ => hwp j i)
      _ ≤ ∑ i ∈ indices C A, W i := by
        apply Finset.sum_le_sum
        intro i _
        rw [hpoint]
        exact Finset.single_le_sum (fun k _ => hwp k i) (Finset.mem_univ j)
  calc
    modulus C F ≤ ‖W‖^2 := modulus_le_energy C F W hW
    _ ≤ (∑ j, ‖w j‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg W)
      exact norm_sum_le _ _
    _ ≤ (Fintype.card J : ℝ)*∑ j, ‖w j‖^2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖w j‖))
    _ = _ := by simp only [hwe]
theorem exists_modulus_localization [Nonempty J] (C : ι → Set X)
    (hC : ∀ x, ∃ i, x ∈ C i) (F : Set (Set X)) (H : J → Set (Set X))
    (hH : ∀ j, (H j).Nonempty) (hHn : ∀ j A, A ∈ H j → A.Nonempty)
    (hsub : ∀ A ∈ F, ∃ j, ∃ B ∈ H j, B ⊆ A) :
    ∃ j, modulus C F ≤ (Fintype.card J : ℝ)^2 * modulus C (H j) := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun j => modulus C (H j)) Finset.univ_nonempty
  refine ⟨j,(modulus_le_card_mul_sum C hC F H hH hHn hsub).trans ?_⟩
  calc
    (Fintype.card J : ℝ)*∑ k, modulus C (H k) ≤
        (Fintype.card J : ℝ)*∑ _k : J, modulus C (H j) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k hk => hj k hk))
      exact Nat.cast_nonneg _
    _ = _ := by simp [pow_two,mul_assoc]
theorem fixed_localization_subsequence (M : ℕ → ℝ) (m : J → ℕ → ℝ) (C : ℝ)
    (h : ∀ n, ∃ j, M n ≤ C*m j n) :
    ∃ j, ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ n, M (N n) ≤ C*m j (N n) := by
  have hf : ∃ᶠ n in atTop, ∃ j, M n ≤ C*m j n :=
    (Eventually.of_forall h).frequently
  obtain ⟨j,hj⟩ := frequently_exists.mp hf
  obtain ⟨N,hN,hNj⟩ := extraction_of_frequently_atTop hj
  exact ⟨j,N,hN,hNj⟩
end CannonCells
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.SquareMap ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
open Set Topology unitInterval
namespace CannonCharts
open CannonCells
theorem rectangle_modulus_localization {X : Type*} [MetricSpace X] [CompactSpace X]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (C : (n : ℕ) → ι n → Set X) (hC : ∀ n x, ∃ i, x ∈ C n i) :
    ∃ e : Plane → X, IsOpenEmbedding e ∧ diam (e '' box 8) < d ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ n,
        c * modulus (C (N n)) (largeFamily (X := X) d) ≤
          modulus (C (N n)) (stripFamily e) := by
  classical
  obtain ⟨J,e,hJ,he,hdiam,hsub⟩ := finite_strip_localization φ d hd
  let : Nonempty J := hJ.coe_sort
  let H := fun j : J × Fin 4 => stripFamily (e j)
  let K : ℝ := (Fintype.card (J × Fin 4) : ℝ)^2
  have hK : 0 < K := pow_pos (by exact_mod_cast Fintype.card_pos) _
  have hlocal (n : ℕ) : ∃ j : J × Fin 4,
      modulus (C n) (largeFamily (X := X) d) ≤ K*modulus (C n) (H j) := by
    exact exists_modulus_localization (C n) (hC n) (largeFamily d) H
      (fun j => stripFamily_nonempty (e j))
      (fun _ _ h => stripFamily_member_nonempty h) hsub
  obtain ⟨j,N,hN,hNj⟩ := fixed_localization_subsequence
    (fun n => modulus (C n) (largeFamily (X := X) d))
    (fun j n => modulus (C n) (H j)) K hlocal
  refine ⟨e j,he j,hdiam j,K⁻¹,inv_pos.mpr hK,N,hN,?_⟩
  intro n
  calc
    K⁻¹ * modulus (C (N n)) (largeFamily d) ≤
        K⁻¹ * (K * modulus (C (N n)) (H j)) :=
      mul_le_mul_of_nonneg_left (hNj n) (inv_nonneg.mpr hK.le)
    _ = modulus (C (N n)) (stripFamily (e j)) := by rw [← mul_assoc,inv_mul_cancel₀ hK.ne',one_mul]
end CannonCharts
namespace CannonCharts
public def squareMap (z : CannonGrid.Square) : Plane := (1+(z.1:ℝ),12*(z.2:ℝ)-6)
lemma continuous_squareMap : Continuous squareMap := by
  unfold squareMap
  fun_prop
lemma squareMap_injective : Function.Injective squareMap := by
  intro z w h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext
  · apply Subtype.ext
    dsimp [squareMap] at hx
    linarith
  · apply Subtype.ext
    dsimp [squareMap] at hy
    linarith
lemma squareMap_embedding : IsEmbedding squareMap :=
  (continuous_squareMap.isClosedEmbedding squareMap_injective).isEmbedding
lemma squareMap_in_box (z : CannonGrid.Square) :
    squareMap z ∈ Metric.closedBall 0 8 := by
  simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
    max_le_iff,abs_le,squareMap]
  constructor <;> constructor <;> nlinarith [z.1.property.1,z.1.property.2,z.2.property.1,z.2.property.2]
theorem lift_strip_crossing (q : I → Plane) (hq : StripCrossing q) :
    ∃ u v : CannonRectangle.Middle, u.val.1 = 0 ∧ v.val.1 = 1 ∧
      ∃ p : Path u v, ∀ t, squareMap (p t).val = q t := by
  let m : I → CannonRectangle.Middle := fun t =>
    ⟨(⟨(q t).1-1,by constructor <;> linarith [(hq.2.2.2 t).1.1,(hq.2.2.2 t).1.2]⟩,
      ⟨((q t).2+6)/12,by
        have hy := abs_le.mp (hq.2.2.2 t).2
        constructor <;> linarith [hy.1,hy.2]⟩),by
      have hy := abs_le.mp (hq.2.2.2 t).2
      change ((q t).2+6)/12 ∈ Icc (1/3:ℝ) (2/3)
      constructor <;> linarith [hy.1,hy.2]⟩
  have hqc : Continuous q := hq.1
  have hm : Continuous m := by dsimp [m]; fun_prop
  let p : Path (m 0) (m 1) := ⟨⟨m,hm⟩,rfl,rfl⟩
  refine ⟨m 0,m 1,?_,?_,p,?_⟩
  · apply Subtype.ext
    change (q 0).1-1 = 0
    rw [hq.2.1]; norm_num
  · apply Subtype.ext
    change (q 1).1-1 = 1
    rw [hq.2.2.1]; norm_num
  · intro t
    apply Prod.ext <;> dsimp [squareMap,p,m] <;> ring
theorem stripFamily_eq_image {X : Type*} (e : Plane → X) :
    stripFamily e = {A | ∃ B ∈ CannonRectangle.leftRight, A = (e ∘ squareMap) '' B} := by
  ext A
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨u,v,hu,hv,p,hp⟩ := lift_strip_crossing q hq
    refine ⟨Subtype.val '' range p,⟨u,v,hu,hv,p,rfl⟩,?_⟩
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨(p t).val,⟨p t,⟨t,rfl⟩,rfl⟩,by dsimp; rw [hp]⟩
    · rintro ⟨z,⟨m,⟨t,rfl⟩,rfl⟩,rfl⟩
      exact ⟨t,by dsimp; rw [hp]⟩
  · rintro ⟨B,⟨u,v,hu,hv,p,rfl⟩,rfl⟩
    let q : I → Plane := fun t => squareMap (p t).val
    have hq : Continuous q := continuous_squareMap.comp (continuous_subtype_val.comp p.continuous)
    refine ⟨q,⟨hq,?_,?_,?_⟩,?_⟩
    · change 1+((p 0).val.1:ℝ) = 1
      rw [p.source,hu]
      norm_num
    · change 1+((p 1).val.1:ℝ) = 2
      rw [p.target,hv]
      norm_num
    · intro t
      have hy := (p t).property
      change ((p t).val.2:ℝ) ∈ Icc (1/3:ℝ) (2/3) at hy
      change 1+((p t).val.1:ℝ) ∈ Icc 1 2 ∧ |12*((p t).val.2:ℝ)-6| ≤ 2
      constructor
      · constructor <;> nlinarith [(p t).val.1.property.1,(p t).val.1.property.2]
      · rw [abs_le]
        constructor <;> linarith [hy.1,hy.2]
    · ext x
      constructor
      · rintro ⟨_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩
        exact ⟨t,rfl⟩
      · rintro ⟨t,rfl⟩
        exact ⟨(p t).val,⟨p t,⟨t,rfl⟩,rfl⟩,rfl⟩
end CannonCharts
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.SquareMapRange ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open Set Filter Topology
open Set MeasureTheory
open scoped BigOperators
open Set unitInterval
namespace CannonCharts
lemma squareMap_range : range squareMap = Icc (1 : ℝ) 2 ×ˢ Icc (-6 : ℝ) 6 := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    change 1+(w.1:ℝ) ∈ Icc 1 2 ∧ 12*(w.2:ℝ)-6 ∈ Icc (-6) 6
    constructor <;> constructor <;> linarith [w.1.property.1,w.1.property.2,w.2.property.1,w.2.property.2]
  · rintro ⟨hx,hy⟩
    let u : unitInterval := ⟨z.1-1,by constructor <;> linarith [hx.1,hx.2]⟩
    let v : unitInterval := ⟨(z.2+6)/12,by constructor <;> linarith [hy.1,hy.2]⟩
    refine ⟨(u,v),?_⟩
    dsimp [squareMap,u,v]
    ext <;> dsimp <;> ring
lemma squareMap_interior {z : CannonGrid.Square}
    (hx : (z.1:ℝ) ∈ Ioo (0:ℝ) 1) (hy : (z.2:ℝ) ∈ Ioo (0:ℝ) 1) :
    squareMap z ∈ interior (range squareMap) := by
  rw [squareMap_range, interior_prod_eq, interior_Icc, interior_Icc]
  change 1+(z.1:ℝ) ∈ Ioo 1 2 ∧ 12*(z.2:ℝ)-6 ∈ Ioo (-6) 6
  constructor <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
lemma chart_square_interior {X : Type*} [TopologicalSpace X] (e : Plane → X)
    (he : IsOpenEmbedding e) {z : CannonGrid.Square}
    (hx : (z.1:ℝ) ∈ Ioo (0:ℝ) 1) (hy : (z.2:ℝ) ∈ Ioo (0:ℝ) 1) :
    e (squareMap z) ∈ interior (range (e ∘ squareMap)) := by
  apply mem_interior.mpr
  refine ⟨e '' interior (range squareMap),?_,he.isOpenMap _ isOpen_interior,?_⟩
  · rintro y ⟨w,hw,rfl⟩
    obtain ⟨v,rfl⟩ := interior_subset hw
    exact ⟨v,rfl⟩
  · exact mem_image_of_mem e (squareMap_interior hx hy)
end CannonCharts
open Set MeasureTheory
open scoped NNReal ENNReal
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.ChartSquareInterior ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology Metric unitInterval
namespace CannonCharts
lemma chart_square_interior_eq {X : Type*} [TopologicalSpace X] (e : Plane → X)
    (he : IsOpenEmbedding e) :
    interior (range (e ∘ squareMap)) = e '' (Ioo (1:ℝ) 2 ×ˢ Ioo (-6:ℝ) 6) := by
  have hpre : e ⁻¹' range (e ∘ squareMap) = range squareMap := by
    ext z
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,he.injective hw⟩
    · rintro ⟨w,rfl⟩
      exact mem_range_self w
  have hi : e ⁻¹' interior (range (e ∘ squareMap)) = Ioo (1:ℝ) 2 ×ˢ Ioo (-6:ℝ) 6 := by
    rw [he.isOpenMap.preimage_interior_eq_interior_preimage he.continuous,hpre,
      squareMap_range,interior_prod_eq,interior_Icc,interior_Icc]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨w,rfl⟩ := interior_subset hz
    exact ⟨squareMap w,hi ▸ hz,rfl⟩
  · rintro z ⟨w,hw,rfl⟩
    change w ∈ e ⁻¹' interior (range (e ∘ squareMap))
    rwa [hi]
lemma chart_square_pathConnected {X : Type*} [TopologicalSpace X] (e : Plane → X)
    (he : IsOpenEmbedding e) : IsPathConnected (interior (range (e ∘ squareMap))) := by
  rw [chart_square_interior_eq e he]
  exact ((convex_Ioo (𝕜 := ℝ) (1:ℝ) 2).isPathConnected
    ⟨3/2,by norm_num⟩ |>.prod
    ((convex_Ioo (𝕜 := ℝ) (-6:ℝ) 6).isPathConnected
    ⟨0,by norm_num⟩)).image he.continuous
lemma chart_origin_outside_square {X : Type*} [TopologicalSpace X] (e : Plane → X)
    (he : IsOpenEmbedding e) : e (0,0) ∉ interior (range (e ∘ squareMap)) := by
  intro hz
  rw [chart_square_interior_eq e he] at hz
  obtain ⟨w,hw,hwe⟩ := hz
  have hwz : w = (0,0) := he.injective hwe
  subst w
  norm_num at hw
end CannonCharts
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.PathCellIndices ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set unitInterval
namespace CannonAnnular
open Metric
public noncomputable def pathCellIndices {Y β : Type*} [PseudoMetricSpace Y] [Fintype β]
    (ξ : β → Y) (s : ℝ) {u v : Y} (p : Path u v) : Finset β := by
  classical
  exact Finset.univ.filter (fun j => ∃ t, dist (p t) (ξ j) < 2*s)
public def MacroscopicAdmissible {Y β : Type*} [PseudoMetricSpace Y] [Fintype β]
    (ξ : β → Y) (s d₀ : ℝ) (ω : β → ℝ) : Prop :=
  (∀ j, 0 ≤ ω j) ∧ ∀ (u v : Y) (p : Path u v),
    d₀ ≤ diam (Set.range p) → 1 ≤ ∑ j ∈ pathCellIndices ξ s p, ω j
lemma exists_outer_point {X : Type*} [PseudoMetricSpace X] (o : X) (R : ℝ)
    (hR : 0 ≤ R) {K : Set X} (hdiam : 4*R < diam K) :
    ∃ y ∈ K, 2*R ≤ dist y o := by
  by_contra hn
  push Not at hn
  have hh : diam K ≤ 4*R := by
    apply diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    have hh := dist_triangle x o y
    rw [dist_comm o y] at hh
    linarith [hn x hx, hn y hy]
  exact (not_lt_of_ge hh) hdiam
theorem annular_interval_cover {X Y α β : Type*} [MetricSpace X] [MetricSpace Y]
    [LocallyPathConnectedSpace X] [Fintype α] [Fintype β]
    (q : α → X) (ξ : β → Y) (h : X → Y) (hh : Continuous h)
    (f : X → ℝ) (L U : α → ℝ) (o : X) (R r C d₀ a b : ℝ)
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R/2) (hC : 0 ≤ C)
    (hnet : ∀ y, R ≤ dist y o → dist y o ≤ 2*R → ∃ i, dist (q i) y ≤ r)
    (hzoom : ∀ u v, dist u o ≤ 3*R → dist v o ≤ 3*R →
      dist (h u) (h v) ≤ C/R * dist u v)
    (hlarge : ∀ u v, dist u o ≤ 2*R → dist v o ≤ 2*R →
      R ≤ dist u v → d₀ ≤ dist (h u) (h v))
    (hrange : ∀ i z, dist z (q i) ≤ 2*r → f z ∈ Icc (L i) (U i))
    (ω : β → ℝ) (hω : MacroscopicAdmissible ξ (r/R) d₀ ω)
    (Clevel : ℝ → Set X)
    (hlevel : ∀ t ∈ Ioo a b, IsPreconnected (Clevel t) ∧
      4*R < diam (Clevel t) ∧ (∃ x ∈ Clevel t, dist x o ≤ R/2) ∧
      ∀ z ∈ Clevel t, f z = t) :
    ∀ t ∈ Ioo a b, 1 ≤ ∑ i,
      (Icc (L i) (U i)).indicator
        (fun _ : ℝ => ∑ j ∈ Finset.univ.filter
          (fun j => dist (ξ j) (h (q i)) ≤ (C+2)*(r/R)), ω j) t := by
  classical
  intro t ht
  obtain ⟨hc, hd, ⟨x, hx, hxr⟩, hf⟩ := hlevel t ht
  obtain ⟨y, hy, hyr⟩ := exists_outer_point o R hR.le hd
  let V : Set X := ⋃ z ∈ Clevel t, ball z (r/4)
  have hV : IsOpen V := isOpen_iUnion (fun z => isOpen_iUnion (fun _ => isOpen_ball))
  have hCV : Clevel t ⊆ V := by
    intro z hz
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, by simp [hr]⟩⟩
  obtain ⟨u, v, p, hpV, hu, hv, huv, hp⟩ := annular_path_near_continuum
    o R (2*R) (by linarith) (Clevel t) V hc hV hCV hx hy (by linarith) hyr
  let p' : Path (h u) (h v) := p.map hh
  have hmacro : d₀ ≤ diam (Set.range p') := by
    have hsep := hlarge u v (by linarith) hv.le (by linarith)
    apply hsep.trans
    exact dist_le_diam_of_mem (isCompact_range p'.continuous).isBounded
      ⟨0, p'.source⟩ ⟨1, p'.target⟩
  have hadm := hω.2 (h u) (h v) p' hmacro
  apply interval_cover_of_charging _ ω L U hω.1 t (pathCellIndices ξ (r/R) p') hadm
  intro j hj
  obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hj).2
  change dist (h (p s)) (ξ j) < 2*(r/R) at hs
  have hsV := hpV (Set.mem_range_self s)
  obtain ⟨z, hz⟩ := mem_iUnion.mp hsV
  obtain ⟨hzC, hzs⟩ := mem_iUnion.mp hz
  have hnear : dist z (p s) ≤ r/4 := by
    rw [mem_ball, dist_comm] at hzs
    exact hzs.le
  obtain ⟨i, _, _, hit, hij⟩ := annular_net_charge q h f L U o (p s) z (ξ j)
    R r C t hR hr.le hrR hC (hp s) (hnet (p s) (hp s).1 (hp s).2)
    hzoom (by simpa only [dist_comm] using hs.le) hnear (hf z hzC) hrange
  exact ⟨i, hit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
end CannonAnnular
namespace CannonAnnular
open Metric
theorem annular_comparison {X Y α β γ : Type*} [MetricSpace X] [MetricSpace Y]
    [LocallyPathConnectedSpace X] [Fintype α] [Fintype β] [Fintype γ]
    (q : α → X) (ξ : β → Y) (p : γ → X) (h : X → Y) (hh : Continuous h)
    (f : X → ℝ) (L U : α → ℝ) (o : X) (R r C d d₀ a b : ℝ)
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R/2) (hC : 0 ≤ C)
    (hd : d ≤ R/4) (hab : a ≤ b) (hLU : ∀ i, L i ≤ U i)
    (hq : ∀ i, R/2 ≤ dist (q i) o ∧ dist (q i) o ≤ 3*R)
    (hnet : ∀ y, R ≤ dist y o → dist y o ≤ 2*R → ∃ i, dist (q i) y ≤ r)
    (hzoom : ∀ u v, dist u o ≤ 3*R → dist v o ≤ 3*R →
      dist (h u) (h v) ≤ C/R * dist u v)
    (hlarge : ∀ u v, dist u o ≤ 2*R → dist v o ≤ 2*R →
      R ≤ dist u v → d₀ ≤ dist (h u) (h v))
    (hrange : ∀ i z, dist z (q i) ≤ 2*r → f z ∈ Icc (L i) (U i))
    (ω : β → ℝ) (hω : MacroscopicAdmissible ξ (r/R) d₀ ω)
    (ρ : γ → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
    (hlocal : ∀ i, U i - L i ≤ ∑ j ∈ Finset.univ.filter
      (fun j => dist (p j) (q i) ≤ d), ρ j)
    (Clevel : ℝ → Set X)
    (hlevel : ∀ t ∈ Ioo a b, IsPreconnected (Clevel t) ∧
      4*R < diam (Clevel t) ∧ (∃ x ∈ Clevel t, dist x o ≤ R/2) ∧
      ∀ z ∈ Clevel t, f z = t)
    (kr kc lr lc : ℕ)
    (hTrow : ∀ i, (Finset.univ.filter
      (fun j => dist (ξ j) (h (q i)) ≤ (C+2)*(r/R))).card ≤ kr)
    (hTcol : ∀ j, (Finset.univ.filter
      (fun i => dist (ξ j) (h (q i)) ≤ (C+2)*(r/R))).card ≤ kc)
    (hSrow : ∀ i, (Finset.univ.filter
      (fun j => dist (p j) (q i) ≤ d)).card ≤ lr)
    (hScol : ∀ j, (Finset.univ.filter
      (fun i => dist (p j) (q i) ≤ d)).card ≤ lc) :
    (b-a)^2 ≤ ((kr:ℝ)*kc*lr*lc) * (∑ j, (ω j)^2) *
      (∑ j ∈ Finset.univ.filter
        (fun j => R/4 ≤ dist (p j) o ∧ dist (p j) o ≤ 4*R), (ρ j)^2) := by
  classical
  let T (i : α) := Finset.univ.filter
    (fun j => dist (ξ j) (h (q i)) ≤ (C+2)*(r/R))
  let S (i : α) := Finset.univ.filter (fun j => dist (p j) (q i) ≤ d)
  let A := Finset.univ.filter
    (fun j => R/4 ≤ dist (p j) o ∧ dist (p j) o ≤ 4*R)
  let w (j : γ) := if j ∈ A then ρ j else 0
  have hn : ∀ j, 0 ≤ w j := by
    intro j
    dsimp [w]
    split_ifs
    · exact hρ j
    · exact le_rfl
  have hloc : ∀ i, U i - L i ≤ ∑ j ∈ S i, w j := by
    intro i
    apply (hlocal i).trans_eq
    apply Finset.sum_congr rfl
    intro j hj
    have hja : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      charged_center_in_annulus o (q i) (p j) R d hR.le (hq i)
        (Finset.mem_filter.mp hj).2 hd⟩
    simp [w, hja]
  have hcover := annular_interval_cover q ξ h hh f L U o R r C d₀ a b
    hR hr hrR hC hnet hzoom hlarge hrange ω hω Clevel hlevel
  have henergy := annular_energy_transfer T S ω w L U a b hab hω.1 hn hLU
    hloc kr kc lr lc hTrow (by simpa [T] using hTcol)
    hSrow (by simpa [S] using hScol) hcover
  have hwE : (∑ j, (w j)^2) = ∑ j ∈ A, (ρ j)^2 := by
    simp [w]
  rw [hwE] at henergy
  exact henergy
end CannonAnnular
open Set Metric
namespace CannonAnnular
open CannonPacking Metric
theorem exists_packed_annular_constant {X : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X] (Q : ℕ) (CP C c A : ℝ)
    (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (hC : 0 ≤ C) (hc : 0 < c) (hA : 0 < A) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
      (q : α → X) (ξ : β → X) (p : γ → X) (h : X → X), Continuous h →
      ∀ (f : X → ℝ) (L U : α → ℝ) (o : X) (R r d₀ a b : ℝ),
      0 < R → 0 < r → r ≤ R/2 → A*r ≤ R/4 →
      max (C+2) (max c 1)*(r/R) ≤ 1 → max A 1*r ≤ 1 →
      a ≤ b → (∀ i, L i ≤ U i) →
      (∀ i, R/2 ≤ dist (q i) o ∧ dist (q i) o ≤ 3*R) →
      (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
      (∀ i j, i ≠ j → r/R ≤ dist (ξ i) (ξ j)) →
      (∀ i j, i ≠ j → r ≤ dist (p i) (p j)) →
      (∀ y, R ≤ dist y o → dist y o ≤ 2*R → ∃ i, dist (q i) y ≤ r) →
      (∀ u v, dist u o ≤ 3*R → dist v o ≤ 3*R →
        dist (h u) (h v) ≤ C/R * dist u v) →
      (∀ u v, dist u o ≤ 3*R → dist v o ≤ 3*R →
        c/R * dist u v ≤ dist (h u) (h v)) →
      (∀ u v, dist u o ≤ 2*R → dist v o ≤ 2*R →
        R ≤ dist u v → d₀ ≤ dist (h u) (h v)) →
      (∀ i z, dist z (q i) ≤ 2*r → f z ∈ Icc (L i) (U i)) →
      ∀ (ω : β → ℝ), MacroscopicAdmissible ξ (r/R) d₀ ω →
      ∀ (ρ : γ → ℝ), (∀ j, 0 ≤ ρ j) →
      (∀ i, U i-L i ≤ ∑ j ∈ Finset.univ.filter
        (fun j => dist (p j) (q i) ≤ A*r), ρ j) →
      ∀ (Clevel : ℝ → Set X),
      (∀ t ∈ Ioo a b, IsPreconnected (Clevel t) ∧
        4*R < diam (Clevel t) ∧ (∃ x ∈ Clevel t, dist x o ≤ R/2) ∧
        ∀ z ∈ Clevel t, f z = t) →
      (b-a)^2 ≤ E*(∑ j, (ω j)^2)*
        (∑ j ∈ Finset.univ.filter
          (fun j => R/4 ≤ dist (p j) o ∧ dist (p j) o ≤ 4*R), (ρ j)^2) := by
  classical
  have hC2 : 0 < C+2 := by linarith
  obtain ⟨kr, hkr⟩ := exists_overlap_bound Q CP (C+2) 1 hpack hCP hC2 zero_lt_one
  obtain ⟨kc, hkc⟩ := exists_overlap_bound Q CP (C+2) c hpack hCP hC2 hc
  obtain ⟨lr, hlr⟩ := exists_overlap_bound Q CP A 1 hpack hCP hA zero_lt_one
  obtain ⟨lc, hlc⟩ := exists_overlap_bound Q CP A 1 hpack hCP hA zero_lt_one
  refine ⟨(kr:ℝ)*kc*lr*lc, by positivity, ?_⟩
  intro α β γ _ _ _ q ξ p h hh f L U o R r d₀ a b hR hr hrR hAr
    hscaleT hscaleS hab hLU hq hqsep hξsep hpsep hnet hzoom hlow hlarge
    hrange ω hω ρ hρ hlocal Clevel hlevel
  have hrdiv : 0 < r/R := div_pos hr hR
  have hscale1 : max (C+2) 1*(r/R) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl (le_max_right ..)) hrdiv.le).trans hscaleT
  have hscalec : max (C+2) c*(r/R) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl (le_max_left ..)) hrdiv.le).trans hscaleT
  have hrow (i : α) := hkr (ι := β) ξ Finset.univ (h (q i)) (r/R) hrdiv hscale1
    (by simpa using hξsep)
  have himsep (i j : α) (hne : i ≠ j) : c*(r/R) ≤ dist (h (q i)) (h (q j)) := by
    calc
      c*(r/R) = c/R*r := by ring
      _ ≤ c/R*dist (q i) (q j) :=
        mul_le_mul_of_nonneg_left (hqsep i j hne) (div_nonneg hc.le hR.le)
      _ ≤ dist (h (q i)) (h (q j)) := hlow _ _ (hq i).2 (hq j).2
  have hcol (j : β) := hkc (ι := α) (fun i => h (q i)) Finset.univ (ξ j) (r/R)
    hrdiv hscalec (by simpa using himsep)
  have hsrow (i : α) := hlr (ι := γ) p Finset.univ (q i) r hr hscaleS
    (by simpa using hpsep)
  have hscol (j : γ) := hlc (ι := α) q Finset.univ (p j) r hr hscaleS
    (by simpa using hqsep)
  exact annular_comparison q ξ p h hh f L U o R r C (A*r) d₀ a b
    hR hr hrR hC hAr hab hLU hq hnet hzoom hlarge hrange ω hω ρ hρ hlocal
    Clevel hlevel kr kc lr lc
    (by simpa only [dist_comm] using hrow) hcol
    (by simpa only [one_mul, dist_comm] using hsrow) hscol
end CannonAnnular
end
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
lemma level_radial_hit {X : Type*} [MetricSpace X] (x : X) (K : Set X)
    (hK : IsPreconnected K) {b : ℝ} (hb : 0 ≤ b)
    (hinner : ∃ y ∈ K, dist y x ≤ b) (hdiam : 2*b < diam K) :
    ∃ w ∈ K, dist w x = b := by
  obtain ⟨y,hy,hyb⟩ := hinner
  obtain ⟨z,hz,hzb⟩ := exists_outer_point x (b/2) (by linarith) (by linarith : 4*(b/2) < diam K)
  exact hK.intermediate_value hy hz (continuous_id.dist continuous_const).continuousOn
    ⟨hyb,by dsimp; linarith⟩
theorem unmarked_level_detection {X : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X] {ι β : Type*} [Fintype ι] [Fintype β]
    (q : ι → X) (ξ : β → X) (h : X → X) (hh : Continuous h)
    (x w z : X) (A Ω K : Set X) (f : X → ℝ) (lo hi σ : ι → ℝ)
    (large : ι → Prop) (r s C d₀ b t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) (hC : 0 ≤ C)
    (hK : IsPreconnected K) (hwK : w ∈ K) (hdiam : 4*s < diam K)
    (hwb : dist w x = b) (hwz : dist w z ≤ s)
    (hregion : ∀ v, dist v w ≤ s → v ∈ A)
    (hdomain : ∀ v, dist v w ≤ s+r/4 → v ∈ Ω)
    (hlevel : ∀ v ∈ K, v ∈ Ω → f v = t)
    (hnet : ∀ v ∈ A, ∃ i, dist (q i) v ≤ r)
    (hupper : ∀ v v', dist v z ≤ 3*s → dist v' z ≤ 3*s →
      dist (h v) (h v') ≤ C/s*dist v v')
    (hlower : ∀ v v', dist v z ≤ 2*s → dist v' z ≤ 2*s →
      s ≤ dist v v' → d₀ ≤ dist (h v) (h v'))
    (hrange : ∀ i v, v ∈ Ω → dist v (q i) ≤ 2*r → f v ∈ Icc (lo i) (hi i))
    (ω : β → ℝ) (hω : MacroscopicAdmissible ξ (r/s) d₀ ω)
    (hσ : ∀ i, 0 ≤ σ i)
    (hpay : ∀ i, dist (q i) z ≤ 3*s →
      (∑ j ∈ univ.filter (fun j => dist (ξ j) (h (q i)) ≤ (C+2)*(r/s)), ω j) ≤ σ i)
    (hunmarked : ∀ i, large i → |dist (q i) x-b| ≤ 5*s → t ∈ Icc (lo i) (hi i) → False) :
    1 ≤ ∑ i, (Icc (lo i) (hi i)).indicator
      (fun _ : ℝ => if |dist (q i) x-b| ≤ 5*s ∧ ¬ large i then σ i else 0) t := by
  classical
  let V : Set X := ⋃ v ∈ K, ball v (r/4)
  have hV : IsOpen V := isOpen_iUnion (fun v => isOpen_iUnion (fun _ => isOpen_ball))
  have hKV : K ⊆ V := by
    intro v hv
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,by simp [hr]⟩⟩
  obtain ⟨v,hv,hvs⟩ := exists_outer_point w s hs.le hdiam
  obtain ⟨u,v',π,hπV,hu,hv',huv,hπ⟩ := annular_path_near_continuum w 0 s hs K V
    hK hV hKV hwK hv (by simp) (by linarith)
  have hzπ : ∀ a, dist (π a) z ≤ 2*s := by
    intro a
    exact (dist_triangle (π a) w z).trans (by linarith [(hπ a).2])
  let π' := π.map hh
  have hmacro : d₀ ≤ diam (range π') := by
    have h₁ : dist u z ≤ 2*s := by simpa only [π.source] using hzπ 0
    have h₂ : dist v' z ≤ 2*s := by simpa only [π.target] using hzπ 1
    exact (hlower u v' h₁ h₂ (by linarith)).trans
      (dist_le_diam_of_mem (isCompact_range π'.continuous).isBounded
        ⟨0,π'.source⟩ ⟨1,π'.target⟩)
  have hadm := hω.2 (h u) (h v') π' hmacro
  let eligible := univ.filter (fun i => |dist (q i) x-b| ≤ 5*s ∧
    ¬ large i ∧ t ∈ Icc (lo i) (hi i) ∧ dist (q i) z ≤ 3*s)
  let rel i := univ.filter (fun j => dist (ξ j) (h (q i)) ≤ (C+2)*(r/s))
  have hcharge : ∀ j ∈ pathCellIndices ξ (r/s) π', ∃ i ∈ eligible, j ∈ rel i := by
    intro j hj
    obtain ⟨a,ha⟩ := (mem_filter.mp hj).2
    obtain ⟨i,hqi⟩ := hnet (π a) (hregion _ (hπ a).2)
    have hiw : dist (q i) w ≤ r+s := (dist_triangle (q i) (π a) w).trans (by linarith [(hπ a).2])
    have hiz : dist (q i) z ≤ 3*s := (dist_triangle (q i) w z).trans (by linarith)
    obtain ⟨v',hv'⟩ := mem_iUnion.mp (hπV (mem_range_self a))
    obtain ⟨hv'K,hv'π⟩ := mem_iUnion.mp hv'
    have hv'π : dist v' (π a) < r/4 := by simpa only [mem_ball,dist_comm] using hv'π
    have hv'Ω : v' ∈ Ω := hdomain _ ((dist_triangle v' (π a) w).trans (by linarith [(hπ a).2]))
    have htv : t ∈ Icc (lo i) (hi i) := by
      rw [← hlevel v' hv'K hv'Ω]
      apply hrange i v' hv'Ω
      have hd := dist_triangle v' (π a) (q i)
      rw [dist_comm (π a) (q i)] at hd
      linarith
    have hib : |dist (q i) x-b| ≤ 5*s := by
      rw [← hwb]
      exact (abs_dist_sub_le (q i) w x).trans (by linarith)
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,hib,fun hl => hunmarked i hl hib htv,htv,hiz⟩,?_⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have ht : dist (h (π a)) (h (q i)) ≤ C/s*r := by
      apply (hupper _ _ (by linarith [hzπ a]) hiz).trans
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using hqi) (div_nonneg hC hs.le)
    have ha' : dist (ξ j) (h (π a)) ≤ 2*(r/s) := by
      simpa only [Path.map_coe,π',dist_comm,Function.comp_apply] using ha.le
    calc
      _ ≤ dist (ξ j) (h (π a)) + dist (h (π a)) (h (q i)) := dist_triangle _ _ _
      _ ≤ 2*(r/s)+C/s*r := add_le_add ha' ht
      _ = _ := by ring
  have hchargeSum := finite_charge_cover eligible (pathCellIndices ξ (r/s) π') rel ω hω.1 hcharge
  have hbound : (∑ i ∈ eligible, ∑ j ∈ rel i, ω j) ≤ ∑ i ∈ eligible, σ i := by
    apply sum_le_sum
    intro i hi
    exact hpay i (mem_filter.mp hi).2.2.2.2
  apply hadm.trans (hchargeSum.trans (hbound.trans _))
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  by_cases he : |dist (q i) x-b| ≤ 5*s ∧ ¬ large i ∧ t ∈ Icc (lo i) (hi i) ∧ dist (q i) z ≤ 3*s
  · have hnear : |dist (q i) x-b| ≤ 5*s ∧ ¬ large i := ⟨he.1,he.2.1⟩
    simp only [if_pos he,indicator_of_mem he.2.2.1,if_pos hnear]
    exact le_rfl
  · rw [if_neg he]
    exact Set.indicator_nonneg (fun _ _ => by split_ifs; exact hσ i; exact le_rfl) _
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
lemma sparse_transfer_energy {ι β : Type*} [Fintype ι] [Fintype β]
    (f : β → ι → ℝ) (near : β → ι → Prop) (N : ℕ) (E : ℝ)
    (hsupport : ∀ z i, ¬ near z i → f z i = 0)
    (hmult : ∀ i, (univ.filter (fun z => near z i)).card ≤ N)
    (he : ∀ z, ∑ i, (f z i)^2 ≤ E) :
    (∑ i, (∑ z, f z i)^2) ≤ (N : ℝ) * Fintype.card β * E := by
  classical
  have hrow (i : ι) : (∑ z, f z i)^2 ≤ (N : ℝ)*∑ z, (f z i)^2 := by
    let S := univ.filter (fun z => near z i)
    have heq : ∑ z, f z i = ∑ z ∈ S, f z i := by
      symm
      apply sum_filter_of_ne
      intro z _ hz
      by_contra hn
      exact hz (hsupport z i hn)
    rw [heq]
    have hCS := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun z => f z i)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hCS
    calc
      _ ≤ (S.card : ℝ)*(∑ z ∈ S, (f z i)^2) := hCS
      _ ≤ (N : ℝ)*(∑ z, (f z i)^2) := by
        apply mul_le_mul (by exact_mod_cast hmult i)
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => sq_nonneg _))
          (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  calc
    _ ≤ ∑ i, (N : ℝ)*∑ z, (f z i)^2 := sum_le_sum (fun i _ => hrow i)
    _ = (N : ℝ)*∑ z, ∑ i, (f z i)^2 := by rw [← mul_sum,sum_comm]
    _ ≤ (N : ℝ)*∑ _z : β, E := mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => he z)) (by positivity)
    _ = _ := by simp; ring
theorem exists_local_transfer_constant {X : Type*} [MetricSpace X]
    (Q : ℕ) (CP A c : ℝ) (hpack : PolynomialPacking (X := X) Q CP)
    (hCP : 0 ≤ CP) (hA : 0 < A) (hc : 0 < c) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {ι β : Type*} [Fintype ι] [Fintype β]
      (q : ι → X) (ξ : β → X) (h : X → X) (z : X) (r s : ℝ),
      0 < r → 0 < s → max A (max c 1)*(r/s) ≤ 1 →
      (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
      (∀ i j, i ≠ j → r/s ≤ dist (ξ i) (ξ j)) →
      (∀ v v', dist v z ≤ 3*s → dist v' z ≤ 3*s →
        c/s*dist v v' ≤ dist (h v) (h v')) →
      ∀ ω : β → ℝ,
      (∑ i, (if dist (q i) z ≤ 3*s then
        ∑ j ∈ univ.filter (fun j => dist (ξ j) (h (q i)) ≤ A*(r/s)), ω j else 0)^2) ≤
        E*∑ j, (ω j)^2 := by
  classical
  obtain ⟨kr,hkr⟩ := exists_overlap_bound Q CP A 1 hpack hCP hA zero_lt_one
  obtain ⟨kc,hkc⟩ := exists_overlap_bound Q CP A c hpack hCP hA hc
  refine ⟨(kr:ℝ)*kc,by positivity,?_⟩
  intro ι β _ _ q ξ h z r s hr hs hscale hq hξ hlow ω
  let rel i := if dist (q i) z ≤ 3*s then
    univ.filter (fun j => dist (ξ j) (h (q i)) ≤ A*(r/s)) else ∅
  let S := univ.filter (fun i => dist (q i) z ≤ 3*s)
  have hratio : 0 < r/s := div_pos hr hs
  have hscale₁ : max A 1*(r/s) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl (le_max_right ..)) hratio.le).trans hscale
  have hscalec : max A c*(r/s) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl (le_max_left ..)) hratio.le).trans hscale
  have hrow (i : ι) : (rel i).card ≤ kr := by
    dsimp only [rel]
    split_ifs
    · have hh := hkr ξ univ (h (q i)) (r/s) hratio hscale₁ (by simpa using hξ)
      simpa only [dist_comm] using hh
    · simp
  have hcol (j : β) : (univ.filter (fun i => j ∈ rel i)).card ≤ kc := by
    have him : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c*(r/s) ≤ dist (h (q i)) (h (q j)) := by
      intro i hi j hj hij
      calc
        _ = c/s*r := by ring
        _ ≤ c/s*dist (q i) (q j) := mul_le_mul_of_nonneg_left (hq i j hij) (div_nonneg hc.le hs.le)
        _ ≤ _ := hlow _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have hh := hkc (fun i => h (q i)) S (ξ j) (r/s) hratio hscalec him
    convert hh using 1
    congr 1
    ext i
    by_cases hi : dist (q i) z ≤ 3*s <;> simp [S,rel,hi]
  have he := overlap_energy rel ω kr kc hrow hcol
  convert he using 1
  congr 1
  funext i
  simp only [rel]
  split_ifs <;> simp
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonAnnular
open scoped Classical
theorem node_separated_capacity {X : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X]
    {ι β ζ δ : Type*} [Fintype ι] [Fintype β] [Fintype ζ] [Fintype δ]
    (q : ι → X) (bin : β → ℝ) (aux : ζ → X) (ξ : δ → X)
    (h : ζ → X ≃ₜ X) (x : X) (Ω : Set X) (f : X → ℝ)
    (K : ℝ → Set X) (lo hi t : ι → ℝ)
    (a b A B₀ R r s C c d₀ H L Q E M BinMul : ℝ) (N Naux : ℕ)
    (hab : a < b) (hA : 1 ≤ A) (hAB : A+2 ≤ B₀)
    (hR : 0 < R) (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) (hsR : s ≤ R/4)
    (hC : 0 ≤ C) (hc : 0 < c) (hdc : d₀ ≤ c)
    (hbin : ∀ j, (A+1)*R ≤ bin j ∧ bin j ≤ (B₀-1)*R)
    (hnet : ∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B₀+1)*R →
      ∃ i, dist (q i) v ≤ r)
    (haux : ∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B₀+1)*R →
      ∃ z, dist v (aux z) ≤ s)
    (hΩ : ∀ v, dist v x ≤ (B₀+2)*R → v ∈ Ω)
    (hK : ∀ v ∈ Ioo a b, IsPreconnected (K v))
    (hinner : ∀ v ∈ Ioo a b, ∃ y ∈ K v, dist y x ≤ A*R)
    (hdiam : ∀ v ∈ Ioo a b, 2*B₀*R < diam (K v))
    (hlevel : ∀ v ∈ Ioo a b, ∀ y ∈ K v, y ∈ Ω → f y = v)
    (hlohi : ∀ i, lo i ≤ hi i) (ht : ∀ i, 0 ≤ t i)
    (hlen : ∀ i, clip a b (hi i)-clip a b (lo i) = (b-a)*t i)
    (hrange : ∀ i v, v ∈ Ω → dist v (q i) ≤ 2*r → f v ∈ Icc (lo i) (hi i))
    (hupper : ∀ z v v', dist v (aux z) ≤ 3*s → dist v' (aux z) ≤ 3*s →
      dist (h z v) (h z v') ≤ C/s*dist v v')
    (hlower : ∀ z v v', dist v (aux z) ≤ 3*s → dist v' (aux z) ≤ 3*s →
      c/s*dist v v' ≤ dist (h z v) (h z v'))
    (ω : δ → ℝ) (hω : MacroscopicAdmissible ξ (r/s) d₀ ω)
    (hωmass : ∑ j, (ω j)^2 ≤ M)
    (hlocal : ∀ z, (∑ i, (if dist (q i) (aux z) ≤ 3*s then
      ∑ j ∈ univ.filter (fun j => dist (ξ j) (h z (q i)) ≤ (C+2)*(r/s)), ω j else 0)^2)
      ≤ E*∑ j, (ω j)^2)
    (hmultaux : ∀ i, (univ.filter (fun z => dist (q i) (aux z) ≤ 3*s)).card ≤ Naux)
    (hL : 0 < L) (hQ : 0 < Q) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hBinMul : 0 < BinMul) (hHr : 0 ≤ H*r) (hN : 0 < N)
    (hdegree : ∀ i, (univ.filter (fun j => dist (q i) (q j) ≤ H*r)).card ≤ N)
    (hmult : ∀ i, ((univ.filter (fun j => |dist (q i) x-bin j| ≤ 5*s)).card : ℝ) ≤ BinMul)
    (hlarge : 2*BinMul*N ≤ L*Fintype.card β)
    (hsmall : 4*BinMul^2*((Naux:ℝ)*Fintype.card ζ*(E*M))*N < Q*(Fintype.card β : ℝ)^2) :
    ∃ S : Finset ι, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*r < dist (q i) (q j)) ∧
      1 ≤ ∑ i ∈ S, min (L*t i) (Q*(t i)^2) := by
  classical
  let σz : ζ → ι → ℝ := fun z i => if dist (q i) (aux z) ≤ 3*s then
    ∑ j ∈ univ.filter (fun j => dist (ξ j) (h z (q i)) ≤ (C+2)*(r/s)), ω j else 0
  let σ : ι → ℝ := fun i => ∑ z, σz z i
  have hσz : ∀ z i, 0 ≤ σz z i := by
    intro z i
    dsimp only [σz]
    split_ifs
    · exact sum_nonneg (fun j _ => hω.1 j)
    · exact le_rfl
  have hσ : ∀ i, 0 ≤ σ i := fun i => sum_nonneg (fun z _ => hσz z i)
  have he := sparse_transfer_energy σz (fun z i => dist (q i) (aux z) ≤ 3*s) Naux (E*M)
    (by intro z i hn; simp only [σz,if_neg hn]) hmultaux
    (fun z => (hlocal z).trans (mul_le_mul_of_nonneg_left hωmass hE))
  apply separated_capacity_of_detection q lo hi t σ
    (fun j i => |dist (q i) x-bin j| ≤ 5*s) a b BinMul L Q
    ((Naux:ℝ)*Fintype.card ζ*(E*M)) H r N hab hlohi ht hlen hσ hL hQ hBinMul
    (by positivity) hHr hN hdegree hmult he hlarge hsmall
  intro j v hv hunmarked
  have hbnon : 0 ≤ bin j := by nlinarith only [(hbin j).1,hA,hR]
  obtain ⟨w,hwK,hwb⟩ := level_radial_hit x (K v) (hK v hv) hbnon (by
    obtain ⟨y,hy,hyA⟩ := hinner v hv
    exact ⟨y,hy,by nlinarith only [(hbin j).1,hyA,hR]⟩) (by nlinarith only [hdiam v hv,(hbin j).2,hR])
  have hwann : (A-1)*R ≤ dist w x ∧ dist w x ≤ (B₀+1)*R := by
    rw [hwb]
    constructor <;> nlinarith only [(hbin j).1,(hbin j).2,hR]
  obtain ⟨z,hwz⟩ := haux w hwann.1 hwann.2
  apply unmarked_level_detection q ξ (h z) (h z).continuous x w (aux z)
    {v | (A-1)*R ≤ dist v x ∧ dist v x ≤ (B₀+1)*R} Ω (K v) f lo hi σ
    (fun i => L ≤ Q*t i) r s C d₀ (bin j) v hr hs hrs hC (hK v hv) hwK
    (by nlinarith only [hdiam v hv,hAB,hA,hR,hsR]) hwb hwz
    (by
      intro y hy
      have hyw := dist_triangle y w x
      have hwy := dist_triangle w y x
      rw [dist_comm w y] at hwy
      constructor <;> nlinarith only [(hbin j).1,(hbin j).2,hy,hyw,hwy,hwb,hsR,hR])
    (by
      intro y hy
      apply hΩ
      have hh := dist_triangle y w x
      nlinarith only [(hbin j).2,hh,hy,hwb,hsR,hrs,hR])
    (hlevel v hv) (by intro y hy; exact hnet y hy.1 hy.2)
    (hupper z)
    (by
      intro y y' hy hy' hyy'
      have hh := hlower z y y' (by linarith only [hy,hs]) (by linarith only [hy',hs])
      have hsne : s ≠ 0 := ne_of_gt hs
      have hcs : c/s*s = c := by field_simp
      have hm := mul_le_mul_of_nonneg_left hyy' (div_nonneg hc.le hs.le)
      rw [hcs] at hm
      exact hdc.trans (hm.trans hh))
    hrange ω hω hσ (by
      intro i hi
      have hh : σz z i ≤ σ i := single_le_sum (fun z _ => hσz z i) (mem_univ z)
      simpa only [σz,if_pos hi] using hh)
    hunmarked
end CannonCapacity
end
section
namespace CannonCapacity
open Set Metric Finset CannonAnnular CannonPacking
open scoped Classical
end CannonCapacity
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.SpherePathConnected ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
namespace CannonCharts
open CannonCells CannonDuality CannonAnnular
lemma sphere_pathConnected : PathConnectedSpace SphereTwo := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank]
  simp
lemma largeFamily_nonempty {X : Type*} [MetricSpace X] [PathConnectedSpace X]
    {d : ℝ} (hd : 0 < d) (hdia : d < diam (univ : Set X)) :
    (largeFamily (X := X) d).Nonempty := by
  have hp : ∃ x y : X, d < dist x y := by
    by_contra hn
    push Not at hn
    exact not_le_of_gt hdia (diam_le_of_forall_dist_le hd.le (fun x _ y _ => hn x y))
  obtain ⟨x,y,hxy⟩ := hp
  let p := PathConnectedSpace.somePath x y
  refine ⟨range p,p,p.continuous,rfl,?_⟩
  exact hxy.le.trans (dist_le_diam_of_mem (isCompact_range p.continuous).isBounded
    ⟨0,p.source⟩ ⟨1,p.target⟩)
theorem sphere_macro_modulus_minimum {X ι : Type*} [MetricSpace X] [Fintype ι]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d) (hdia : d < diam (univ : Set X))
    (p : ι → X) (r : ℝ) (hcover : ∀ x, ∃ i, x ∈ ball (p i) (2*r)) :
    0 < modulus (fun i => ball (p i) (2*r)) (largeFamily d) ∧
      ∃ ω : ι → ℝ, MacroscopicAdmissible p r d ω ∧
        (∑ i, (ω i)^2) = modulus (fun i => ball (p i) (2*r)) (largeFamily d) := by
  let : PathConnectedSpace SphereTwo := sphere_pathConnected
  let : PathConnectedSpace X := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  let C := fun i => ball (p i) (2*r)
  obtain ⟨hpos,w,hw,he⟩ := modulus_minimum C hcover (largeFamily_nonempty hd hdia)
    (fun A hA => by obtain ⟨p,_,rfl,_⟩ := hA; exact ⟨p 0,⟨0,rfl⟩⟩)
  refine ⟨hpos,(fun i => w i),?_,?_⟩
  · have ha := (admissible_iff C (largeFamily d) w).mp hw
    refine ⟨ha.1,fun u v q hq => ?_⟩
    have hh := ha.2 (range q) ⟨q,q.continuous,rfl,hq⟩
    have hi : indices C (range q) = pathCellIndices p r q := by
      ext i
      simp only [mem_indices,pathCellIndices,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨x,⟨t,rfl⟩,ht⟩
        exact ⟨t,ht⟩
      · rintro ⟨t,ht⟩
        exact ⟨q t,⟨t,rfl⟩,ht⟩
    rw [hi] at hh
    exact hh
  · rw [← he,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
end CannonCharts
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.Extend ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
open Set Topology unitInterval
open Set Filter Topology
namespace CannonChart
open Set Topology Metric
variable {X Y : Type*}
public def extend (e : X → Y) (f : X → ℝ) : Y → ℝ := Function.extend e f (fun _ => 0)
lemma extend_apply (e : X → Y) (he : Function.Injective e) (f : X → ℝ) (x : X) :
    extend e f (e x) = f x := he.extend_apply f (fun _ => 0) x
lemma extend_image (e : X → Y) (he : Function.Injective e) (f : X → ℝ)
    (A : Set Y) (hA : A ⊆ range e) :
    extend e f '' A = f '' (e ⁻¹' A) := by
  ext t
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := hA hy
    exact ⟨x,hy,(extend_apply e he f x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e x,hx,extend_apply e he f x⟩
lemma continuousOn_extend [TopologicalSpace X] [TopologicalSpace Y] (e : X → Y) (he : IsEmbedding e) (f : X → ℝ)
    (hf : Continuous f) : ContinuousOn (extend e f) (range e) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc := hf.comp he.toHomeomorph.symm.continuous
  convert hc using 1
  funext y
  obtain ⟨x,hx⟩ := y.property
  have hy : y = he.toHomeomorph x := Subtype.ext hx.symm
  subst y
  simp only [Set.domRestrict, Function.comp_apply, Homeomorph.symm_apply_apply]
  exact extend_apply e he.injective f x
end CannonChart
namespace CannonApprox
open CannonGrid CannonLevel CannonChart Metric
theorem exists_chart_lateral_diameter {X : Type*} [MetricSpace X]
    (e : CannonGrid.Square → X) (he : Topology.IsEmbedding e) :
    ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ A : Set CannonGrid.Square, IsCompact A →
      (∃ x ∈ A, x.1 = 0) → (∃ x ∈ A, x.1 = 1) → d₁ ≤ diam (e '' A) := by
  let l : Set CannonGrid.Square := {z | z.1 = 0}
  let r : Set CannonGrid.Square := {z | z.1 = 1}
  have hl : IsCompact l := (isClosed_eq continuous_fst continuous_const).isCompact
  have hr : IsCompact r := (isClosed_eq continuous_fst continuous_const).isCompact
  have hdis : Disjoint (e '' l) (e '' r) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    have hxy := he.injective (hxz.trans hyz.symm)
    have h01 : (0 : unitInterval) = 1 := hx.symm.trans ((congrArg Prod.fst hxy).trans hy)
    exact zero_ne_one h01
  obtain ⟨d,hd,hsep⟩ := Metric.exists_pos_forall_lt_edist
    (hl.image he.continuous) (hr.image he.continuous).isClosed hdis
  refine ⟨d,by exact_mod_cast hd,?_⟩
  intro A hA hAl hAr
  obtain ⟨x,hx,hxl⟩ := hAl
  obtain ⟨y,hy,hyr⟩ := hAr
  have hh := hsep (e x) ⟨x,hxl,rfl⟩ (e y) ⟨y,hyr,rfl⟩
  rw [edist_nndist] at hh
  have hdist : (d : ℝ) ≤ dist (e x) (e y) := by exact_mod_cast hh.le
  exact hdist.trans (dist_le_diam_of_mem (hA.image he.continuous).isBounded
    (mem_image_of_mem e hx) (mem_image_of_mem e hy))
theorem scalar_ambient_level {X : Type*} [MetricSpace X]
    (e : CannonGrid.Square → X) (he : Topology.IsEmbedding e)
    {ι : Type*} [Fintype ι] (C : ι → Set CannonGrid.Square) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hadm : Admissible C ρ) (n : ℕ) (hn : 0 < n)
    (d₁ : ℝ) (hd₁ : ∀ A : Set CannonGrid.Square, IsCompact A →
      (∃ x ∈ A, x.1 = 0) → (∃ x ∈ A, x.1 = 1) → d₁ ≤ diam (e '' A))
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ A : Set X, IsCompact A ∧ IsConnected A ∧ A ⊆ e '' centralRectangle ∧
      d₁ ≤ diam A ∧ (∀ z ∈ A, extend e (scalar C ρ n hn) z = t) ∧
      (∀ {a b : CannonGrid.Square} (p : Path (e a) (e b)),
        (∀ s, p s ∈ range e) → scalar C ρ n hn a < t → t < scalar C ρ n hn b →
        ∃ s, p s ∈ A) := by
  obtain ⟨A,hA,hcon,hcentral,hf,hl,hr,hhit⟩ := scalar_level C ρ hρ hadm n hn ht
  refine ⟨e '' A,hA.image he.continuous,hcon.image e he.continuous.continuousOn,
    image_mono hcentral,hd₁ A hA hl hr,?_,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    rw [extend_apply e he.injective]
    exact hf x hx
  · intro a b p hp ha hb
    obtain ⟨s,hs⟩ := hhit (liftPath e he p hp) ha hb
    refine ⟨s,?_⟩
    rw [← liftPath_apply e he p hp s]
    exact mem_image_of_mem e hs
end CannonApprox
open Set MeasureTheory
open scoped BigOperators
open Set unitInterval
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.Interior ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
namespace CannonChart
public def onInterior {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X → Y) (he : IsEmbedding e) (f : C(X,ℝ)) : C(interior (range e),ℝ) :=
  ⟨fun z => extend e f z.val,
    (continuousOn_extend e he f f.continuous).comp_continuous
      continuous_subtype_val (fun z => interior_subset z.property)⟩
lemma onInterior_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X → Y) (he : IsEmbedding e) (f : C(X,ℝ)) (z : X)
    (hz : e z ∈ interior (range e)) :
    onInterior e he f ⟨e z,hz⟩ = f z := extend_apply e he.injective f z
end CannonChart
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.CirclePacking.Radius ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
section
open Filter Topology
namespace CannonNode
public def radius (ell : ℝ) (k : ℕ) : ℝ := Real.exp (-ell*k)
lemma radius_pos (ell : ℝ) (k : ℕ) : 0 < radius ell k := Real.exp_pos _
lemma radius_add (ell : ℝ) (k d : ℕ) : radius ell (k+d) = radius ell d*radius ell k := by
  simp only [radius,Nat.cast_add, mul_add,Real.exp_add]
  ring
lemma radius_ratio (ell : ℝ) (k d : ℕ) : radius ell k/radius ell (k+d) = Real.exp (ell*d) := by
  simp only [radius, ← Real.exp_sub, Nat.cast_add]
  congr 1
  ring
lemma radius_sub_ratio (ell : ℝ) (k d e : ℕ) (hed : e ≤ d) :
    radius ell (k+d)/radius ell (k+e) = radius ell (d-e) := by
  simp only [radius,← Real.exp_sub,Nat.cast_add,Nat.cast_sub hed]
  congr 1
  ring
lemma radius_antitone {ell : ℝ} (hell : 0 ≤ ell) : Antitone (radius ell) := by
  intro i j hij
  apply Real.exp_le_exp.mpr
  have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hell)
lemma radius_eq_power (ell : ℝ) (k : ℕ) : radius ell k = (Real.exp ell^k)⁻¹ := by
  rw [← Real.exp_nat_mul,← Real.exp_neg]
  unfold radius
  congr 1
  ring
lemma radius_tendsto {ell : ℝ} (hell : 0 < ell) : Tendsto (radius ell) atTop (𝓝 0) := by
  have he : Real.exp (-ell) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hell)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-ell)).le he
  change Tendsto (fun n : ℕ => Real.exp (-ell*n)) atTop (𝓝 0)
  simpa only [radius,← Real.exp_nat_mul, mul_comm] using ht
lemma nat_mul_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => d*n) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => n)
  · intro n
    exact Nat.le_mul_of_pos_left n hd
  · exact tendsto_id
theorem eventually_flow_scales (qdim : ℕ) (ell c₀ H C : ℝ) (hell : 0 < ell) :
    ∀ᶠ n : ℕ in atTop,
      0 < n ∧ radius ell (160*(qdim+1)*n) < 1/4 ∧
      c₀*radius ell (160*(qdim+1)*n) ≤ 1 ∧
      2*(H+3)*radius ell (160*(qdim+1)*n) ≤ 1 ∧
      radius ell (2*n) ≤ 1/4 ∧
      C*radius ell ((160*(qdim+1)-2)*n) ≤ 1 := by
  have hd : 0 < 160*(qdim+1) := by omega
  have he : 0 < 160*(qdim+1)-2 := by omega
  have hdl : Tendsto (fun n : ℕ => radius ell (160*(qdim+1)*n)) atTop (𝓝 0) :=
    (radius_tendsto hell).comp (nat_mul_tendsto hd)
  have hel : Tendsto (fun n : ℕ => radius ell ((160*(qdim+1)-2)*n)) atTop (𝓝 0) :=
    (radius_tendsto hell).comp (nat_mul_tendsto he)
  have h₂l : Tendsto (fun n : ℕ => radius ell (2*n)) atTop (𝓝 0) :=
    (radius_tendsto hell).comp (nat_mul_tendsto (by norm_num : 0 < (2:ℕ)))
  have hcl : Tendsto (fun n : ℕ => c₀*radius ell (160*(qdim+1)*n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdl.const_mul c₀
  have hHl : Tendsto (fun n : ℕ => 2*(H+3)*radius ell (160*(qdim+1)*n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdl.const_mul (2*(H+3))
  have hCl : Tendsto (fun n : ℕ => C*radius ell ((160*(qdim+1)-2)*n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hel.const_mul C
  filter_upwards [eventually_gt_atTop (0:ℕ),
    hdl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hcl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hHl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    h₂l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hCl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hdn hcn hHn h₂n hCn
  exact ⟨hn,hdn,hcn.le,hHn.le,h₂n.le,hCn.le⟩
end CannonNode
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.Lower ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
section
open Set Metric
namespace CannonNode
public def lower {X : Type*} [MetricSpace X] (f : X → ℝ) (y : X) (r : ℝ) : ℝ :=
  sInf (f '' closedBall y r)
public def upper {X : Type*} [MetricSpace X] (f : X → ℝ) (y : X) (r : ℝ) : ℝ :=
  sSup (f '' closedBall y r)
variable {X : Type*} [MetricSpace X] [ProperSpace X]
lemma ball_range {f : X → ℝ} {y : X} {r : ℝ}
    (hf : ContinuousOn f (closedBall y r)) {z : X} (hz : z ∈ closedBall y r) :
    lower f y r ≤ f z ∧ f z ≤ upper f y r := by
  have hc := (isCompact_closedBall y r).image_of_continuousOn hf
  exact ⟨csInf_le hc.bddBelow (mem_image_of_mem f hz),
    le_csSup hc.bddAbove (mem_image_of_mem f hz)⟩
lemma ball_extrema {f : X → ℝ} {y : X} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (closedBall y r)) :
    (∃ z ∈ closedBall y r, f z = lower f y r) ∧
    (∃ z ∈ closedBall y r, f z = upper f y r) := by
  have hc := (isCompact_closedBall y r).image_of_continuousOn hf
  have hne : (f '' closedBall y r).Nonempty := ⟨f y,y,mem_closedBall_self hr,rfl⟩
  exact ⟨hc.sInf_mem hne,hc.sSup_mem hne⟩
lemma lower_le_upper {f : X → ℝ} {y : X} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (closedBall y r)) : lower f y r ≤ upper f y r :=
  (ball_range hf (mem_closedBall_self hr)).1.trans (ball_range hf (mem_closedBall_self hr)).2
lemma ball_range_mono {f : X → ℝ} {y : X} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hf : ContinuousOn f (closedBall y s)) :
    lower f y s ≤ lower f y r ∧ upper f y r ≤ upper f y s := by
  have hsub : closedBall y r ⊆ closedBall y s := closedBall_subset_closedBall hrs
  obtain ⟨⟨z,hz,hzv⟩,⟨w,hw,hwv⟩⟩ := ball_extrema hr (hf.mono hsub)
  exact ⟨hzv ▸ (ball_range hf (hsub hz)).1,hwv ▸ (ball_range hf (hsub hw)).2⟩
public def childLower (a l : ℝ) : ℝ := max a l
public def childUpper (b u : ℝ) : ℝ := min b u
public def fraction (a b l u : ℝ) : ℝ := max 0 (childUpper b u-childLower a l)/(b-a)
lemma fraction_nonneg {a b l u : ℝ} (hab : a < b) : 0 ≤ fraction a b l u :=
  div_nonneg (le_max_left _ _) (sub_pos.mpr hab).le
lemma fraction_le_one {a b l u : ℝ} (hab : a < b) : fraction a b l u ≤ 1 := by
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  dsimp only [childUpper,childLower]
  have hu := min_le_left b u
  have hl := le_max_left a l
  change max 0 (min b u-max a l) ≤ 1*(b-a)
  exact max_le (by linarith only [hab]) (by linarith only [hu,hl])
lemma fraction_pos_iff {a b l u : ℝ} (hab : a < b) :
    0 < fraction a b l u ↔ childLower a l < childUpper b u := by
  rw [fraction,div_pos_iff_of_pos_right (sub_pos.mpr hab),lt_max_iff]
  simp only [lt_self_iff_false,false_or,sub_pos]
lemma child_nested {a b l u : ℝ} :
    Ioo (childLower a l) (childUpper b u) = Ioo a b ∩ Ioo l u := by
  ext t
  simp only [childLower,childUpper,mem_Ioo,mem_inter_iff,max_lt_iff,lt_min_iff]
  tauto
lemma positive_child_length {a b l u : ℝ} (hab : a < b)
    (hpos : 0 < fraction a b l u) :
    childUpper b u-childLower a l = (b-a)*fraction a b l u := by
  have hh := (fraction_pos_iff hab).mp hpos
  rw [fraction,max_eq_right (sub_nonneg.mpr hh.le)]
  field_simp [(sub_pos.mpr hab).ne']
end CannonNode
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.BinNearCard ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
section
section
open Set Metric Finset
namespace CannonCapacity
open scoped Classical
lemma bin_near_card (n : ℕ) (offset s d : ℝ) (hs : 0 < s) :
    (univ.filter (fun i : Fin n => |d-(offset+(i:ℝ)*s)| ≤ 5*s)).card ≤ 11 := by
  classical
  let S := univ.filter (fun i : Fin n => |d-(offset+(i:ℝ)*s)| ≤ 5*s)
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun i => i.val) hS
    have hsub : S.image (fun i => i.val) ⊆ Finset.Icc i.val (i.val+10) := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      refine Finset.mem_Icc.mpr ⟨hmin j hj,?_⟩
      have hi' := abs_le.mp (mem_filter.mp hi).2
      have hj' := abs_le.mp (mem_filter.mp hj).2
      have hr : (j.val:ℝ) ≤ (i.val:ℝ)+10 := by
        change -(5*s) ≤ d-(offset+(i.val:ℝ)*s) ∧ _ at hi'
        change -(5*s) ≤ d-(offset+(j.val:ℝ)*s) ∧ _ at hj'
        nlinarith
      exact_mod_cast hr
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
    exact hc.trans (by simp; omega)
  · change S.card ≤ 11
    rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty]
    norm_num
theorem exists_radial_bins (A R s : ℝ) (hs : 0 < s) (hscale : 2*s ≤ R) :
    ∃ n : ℕ, ∃ bin : Fin n → ℝ,
      R/(2*s) ≤ (n:ℝ) ∧
      (∀ i, (A+1)*R ≤ bin i ∧ bin i ≤ (A+2)*R) ∧
      (∀ i j, i ≠ j → s ≤ |bin i-bin j|) ∧
      (∀ d, (univ.filter (fun i => |d-bin i| ≤ 5*s)).card ≤ 11) := by
  let n := ⌊R/s⌋₊
  let bin : Fin n → ℝ := fun i => (A+1)*R+(i:ℝ)*s
  have hR : 0 < R := by linarith
  have hrs : 0 ≤ R/s := div_nonneg hR.le hs.le
  have hfloor : (n:ℝ) ≤ R/s := Nat.floor_le hrs
  have hfloor' : R/s < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,bin,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*s)).mpr
    have hf := (div_lt_iff₀ hs).mp hfloor'
    nlinarith
  · intro i
    have hi : (i:ℝ) < (n:ℝ) := by exact_mod_cast i.isLt
    have hni : (0:ℝ) ≤ (i:ℝ) := by positivity
    dsimp [bin]
    constructor
    · nlinarith
    · have hns := (le_div_iff₀ hs).mp hfloor
      nlinarith
  · intro i j hij
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hd : 1 ≤ |(i.val:ℝ)-(j.val:ℝ)| := by
      rcases lt_or_gt_of_ne hv with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (Nat.le_of_lt h)))]
        have : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt h)))]
        have : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast h
        linarith
    dsimp only [bin]
    rw [show (A+1)*R+(i:ℝ)*s-((A+1)*R+(j:ℝ)*s) = ((i:ℝ)-(j:ℝ))*s by ring,
      abs_mul,abs_of_pos hs]
    nlinarith
  · intro d
    exact bin_near_card n ((A+1)*R) s d hs
end CannonCapacity
end
section
open Filter Topology
namespace CannonCapacity
lemma subexponential_stretch (M : ℕ → ℝ)
    (hM : ∀ lam : ℝ, 1 < lam → ∃ C : ℝ, 0 < C ∧ ∀ j, M j ≤ C*lam^j)
    (m : ℕ) (hm : 0 < m) (ell : ℝ) (hell : 0 < ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, M (m*n) ≤ C*Real.exp (ell*n) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨C,hC,hbound⟩ := hM (Real.exp (ell/m))
    (Real.one_lt_exp_iff.mpr (div_pos hell hm'))
  refine ⟨C,hC,fun n => ?_⟩
  have hh := hbound (m*n)
  rw [← Real.exp_nat_mul] at hh
  convert hh using 1
  congr 2
  push_cast
  field_simp
lemma eventually_exp_domination (a b C : ℝ) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C*Real.exp (a*n) < Real.exp (b*n) := by
  have ht : Tendsto (fun n : ℕ => (b-a)*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hab)
  have hh := (Real.tendsto_exp_atTop.comp ht).eventually (eventually_gt_atTop C)
  filter_upwards [hh] with n hn
  have hm := mul_lt_mul_of_pos_right hn (Real.exp_pos (a*n))
  dsimp only [Function.comp_apply] at hm
  rw [← Real.exp_add] at hm
  convert hm using 1; congr 1; ring
theorem eventually_capacity_thresholds (qdim : ℕ) (ell C N : ℝ)
    (hell : 0 < ell) (hC : 0 ≤ C) (hN : 0 < N) (M : ℕ → ℝ)
    (_hMnon : ∀ n, 0 ≤ M n)
    (hM : ∀ lam : ℝ, 1 < lam → ∃ C : ℝ, 0 < C ∧ ∀ j, M j ≤ C*lam^j) :
    ∀ᶠ n : ℕ in atTop, ∀ bins E : ℝ,
      Real.exp (2*ell*n)/2 ≤ bins →
      0 ≤ E → E ≤ C*Real.exp (2*qdim*ell*n)*M ((160*(qdim+1)-2)*n) →
      22*N ≤ Real.exp (-ell*n)*bins ∧
      484*E*N < Real.exp (8*(qdim+1)*ell*n)*bins^2 := by
  have hqdim : (0:ℝ) ≤ qdim := Nat.cast_nonneg _
  obtain ⟨C₁,hC₁,hstretch⟩ := subexponential_stretch M hM (160*(qdim+1)-2) (by omega) ell hell
  have hlarge := eventually_exp_domination 0 ell (44*N) hell
  have hsmall := eventually_exp_domination ((2*qdim+1)*ell) ((8*(qdim+1)+4)*ell)
    (1936*C*C₁*N) (by nlinarith only [hell,hqdim])
  filter_upwards [hlarge,hsmall] with n hn hn'
  simp only [zero_mul,Real.exp_zero,mul_one] at hn
  intro bins E hbins hE hEb
  have hx : 0 < Real.exp (ell*n) := Real.exp_pos _
  have hxn : 0 < Real.exp (-ell*n) := Real.exp_pos _
  have hx2 : 0 < Real.exp (2*ell*n) := Real.exp_pos _
  have hqq : 0 < Real.exp (8*(qdim+1)*ell*n) := Real.exp_pos _
  have hEbound : E ≤ C*C₁*Real.exp ((2*qdim+1)*ell*n) := by
    calc
      E ≤ C*Real.exp (2*qdim*ell*n)*M ((160*(qdim+1)-2)*n) := hEb
      _ ≤ C*Real.exp (2*qdim*ell*n)*(C₁*Real.exp (ell*n)) :=
        mul_le_mul_of_nonneg_left (hstretch n) (mul_nonneg hC (Real.exp_pos _).le)
      _ = _ := by rw [show C*Real.exp (2*qdim*ell*n)*(C₁*Real.exp (ell*n)) =
          C*C₁*(Real.exp (2*qdim*ell*n)*Real.exp (ell*n)) by ring,← Real.exp_add]; congr 2; ring
  constructor
  · have hm := mul_le_mul_of_nonneg_left hbins hxn.le
    have hid : Real.exp (-ell*n)*(Real.exp (2*ell*n)/2) = Real.exp (ell*n)/2 := by
      rw [← mul_div_assoc,← Real.exp_add]
      congr 2
      ring
    rw [hid] at hm
    linarith only [hm,hn]
  · have he := mul_le_mul_of_nonneg_right hEbound (by positivity : 0 ≤ (484:ℝ)*N)
    have hbnon : 0 ≤ bins := (div_pos hx2 (by norm_num)).le.trans hbins
    have hsquare := mul_le_mul hbins hbins (by positivity) hbnon
    have htarget := mul_le_mul_of_nonneg_left hsquare hqq.le
    have hid : Real.exp (8*(qdim+1)*ell*n)*((Real.exp (2*ell*n)/2)*(Real.exp (2*ell*n)/2)) =
        Real.exp ((8*(qdim+1)+4)*ell*n)/4 := by
      rw [show (Real.exp (2*ell*n)/2)*(Real.exp (2*ell*n)/2) =
        (Real.exp (2*ell*n)*Real.exp (2*ell*n))/4 by ring, ← mul_div_assoc,
        ← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    rw [hid] at htarget
    nlinarith only [he,htarget,hn']
end CannonCapacity
end
namespace CannonCapacity
open Set Metric Finset CannonPacking CannonAnnular Filter Topology
open scoped Classical
theorem uniform_separated_capacity {X : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X] (qdim : ℕ) (CP A B₀ H C c d₀ ell : ℝ)
    (hpack : PolynomialPacking (X:=X) qdim CP) (hCP : 0 ≤ CP)
    (hA : 1 ≤ A) (hAB : A+3 ≤ B₀) (hH : 0 < H)
    (hC : 0 ≤ C) (hc : 0 < c) (hdc : d₀ ≤ c) (hell : 0 < ell)
    (M : ℕ → ℝ) (hMnon : ∀ j, 0 ≤ M j)
    (hM : ∀ lam : ℝ, 1 < lam → ∃ C : ℝ, 0 < C ∧ ∀ j, M j ≤ C*lam^j) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι ζ δ : Type*} [Fintype ι] [Fintype ζ] [Fintype δ]
      (q : ι → X) (aux : ζ → X) (ξ : δ → X) (h : ζ → X ≃ₜ X)
      (x : X) (Ω : Set X) (f : X → ℝ) (K : ℝ → Set X)
      (lo hi t : ι → ℝ) (a b R r s : ℝ),
      a < b → 0 < R → 0 < r → 0 < s → r ≤ s → s ≤ R/4 →
      (B₀+1)*R ≤ 1 → max H 1*r ≤ 1 → 3*s ≤ 1 →
      max (C+2) (max c 1)*(r/s) ≤ 1 →
      R/s = Real.exp (2*ell*n) →
      (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
      (∀ i j, i ≠ j → s ≤ dist (aux i) (aux j)) →
      (∀ i j, i ≠ j → r/s ≤ dist (ξ i) (ξ j)) →
      (∀ z, dist x (aux z) ≤ (B₀+1)*R) →
      (∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B₀+1)*R → ∃ i, dist (q i) v ≤ r) →
      (∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B₀+1)*R → ∃ z, dist v (aux z) ≤ s) →
      (∀ v, dist v x ≤ (B₀+2)*R → v ∈ Ω) →
      (∀ v ∈ Ioo a b, IsPreconnected (K v)) →
      (∀ v ∈ Ioo a b, ∃ y ∈ K v, dist y x ≤ A*R) →
      (∀ v ∈ Ioo a b, 2*B₀*R < diam (K v)) →
      (∀ v ∈ Ioo a b, ∀ y ∈ K v, y ∈ Ω → f y=v) →
      (∀ i, lo i ≤ hi i) → (∀ i, 0 ≤ t i) →
      (∀ i, clip a b (hi i)-clip a b (lo i) = (b-a)*t i) →
      (∀ i v, v ∈ Ω → dist v (q i) ≤ 2*r → f v ∈ Icc (lo i) (hi i)) →
      (∀ z v v', dist v (aux z) ≤ 3*s → dist v' (aux z) ≤ 3*s →
        dist (h z v) (h z v') ≤ C/s*dist v v' ∧ c/s*dist v v' ≤ dist (h z v) (h z v')) →
      ∀ ω : δ → ℝ, MacroscopicAdmissible ξ (r/s) d₀ ω →
      (∑ i, (ω i)^2) ≤ M ((160*(qdim+1)-2)*n) →
      ∃ S : Finset ι, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*r < dist (q i) (q j)) ∧
        1 ≤ ∑ i ∈ S, min (Real.exp (-ell*n)*t i) (Real.exp (8*(qdim+1)*ell*n)*(t i)^2) := by
  classical
  obtain ⟨Nt,hNt,htransfer⟩ := exists_local_transfer_constant qdim CP (C+2) c
    hpack hCP (by linarith) hc
  obtain ⟨Naux,hauxcount⟩ := exists_overlap_bound qdim CP 3 1 hpack hCP (by norm_num) zero_lt_one
  obtain ⟨Ndeg,hdegcount⟩ := exists_overlap_bound qdim CP H 1 hpack hCP hH zero_lt_one
  let N := Ndeg+1
  have hN : 0 < N := by dsimp [N]; omega
  have hB : 0 ≤ B₀+1 := by linarith
  let Ctotal := (Naux:ℝ)*CP*(B₀+1)^qdim*Nt
  have hCt : 0 ≤ Ctotal := by dsimp [Ctotal]; positivity
  have hthresh := eventually_capacity_thresholds qdim ell Ctotal N hell hCt
    (by exact_mod_cast hN) M hMnon hM
  filter_upwards [hthresh] with n hn
  intro ι ζ δ _ _ _ q aux ξ h x Ω f K lo hi t a b R r s hab hR hr hs hrs hsR
    hrad hdegscale hauxscale htransscale hratio hq haux hξ hauxloc hnet hauxnet hΩ
    hK hinner hdiam hlevel hlohi ht hlen hrange hmap ω hω hωmass
  obtain ⟨nb,bin,hnb,hbin,_hbinsep,hbinmul⟩ := exists_radial_bins A R s hs (by linarith)
  have hdegree (i : ι) : (univ.filter (fun j => dist (q i) (q j) ≤ H*r)).card ≤ N := by
    exact (hdegcount q univ (q i) r hr hdegscale (by intro i _ j _ hij; simpa only [one_mul] using hq i j hij)).trans (by dsimp [N]; omega)
  have hmultaux (i : ι) : (univ.filter (fun z => dist (q i) (aux z) ≤ 3*s)).card ≤ Naux := by
    exact hauxcount aux univ (q i) s hs (by simpa using hauxscale) (by intro i _ j _ hij; simpa only [one_mul] using haux i j hij)
  have hcardaux : (Fintype.card ζ:ℝ) ≤ CP*(B₀+1)^qdim*Real.exp (2*qdim*ell*n) := by
    have hh := indexed_packing qdim CP hpack aux univ x ((B₀+1)*R) s hs
      (by nlinarith only [hsR,hA,hAB,hR]) hrad (by simpa using hauxloc) (by simpa using haux)
    simp only [card_univ] at hh
    have hid : CP*((B₀+1)*R/s)^qdim = CP*(B₀+1)^qdim*Real.exp (2*qdim*ell*n) := by
      rw [mul_div_assoc,hratio,mul_pow,← Real.exp_nat_mul, ← mul_assoc]
      congr 2
      ring
    exact hh.trans_eq hid
  let Etot := (Naux:ℝ)*Fintype.card ζ*(Nt*M ((160*(qdim+1)-2)*n))
  have hEtot : 0 ≤ Etot := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg hNt (hMnon _))
  have hEtotbound : Etot ≤ Ctotal*Real.exp (2*qdim*ell*n)*M ((160*(qdim+1)-2)*n) := by
    have hh := mul_le_mul_of_nonneg_left hcardaux (by positivity : (0:ℝ) ≤ Naux)
    have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg hNt (hMnon ((160*(qdim+1)-2)*n)))
    exact hh'.trans_eq (by dsimp only [Ctotal]; ring)
  have hbinlower : Real.exp (2*ell*n)/2 ≤ (Fintype.card (Fin nb):ℝ) := by
    rw [← hratio,Fintype.card_fin]
    convert hnb using 1; ring
  obtain ⟨hlarge,hsmall⟩ := hn (Fintype.card (Fin nb)) Etot hbinlower hEtot hEtotbound
  apply node_separated_capacity q bin aux ξ h x Ω f K lo hi t a b A B₀ R r s C c d₀ H
    (Real.exp (-ell*n)) (Real.exp (8*(qdim+1)*ell*n)) Nt (M ((160*(qdim+1)-2)*n)) 11 N Naux
    hab hA (by linarith) hR hr hs hrs hsR hC hc hdc ?_ hnet hauxnet hΩ hK hinner hdiam hlevel
    hlohi ht hlen hrange (fun z v v' hv hv' => (hmap z v v' hv hv').1)
    (fun z v v' hv hv' => (hmap z v v' hv hv').2) ω hω hωmass ?_ hmultaux
    (Real.exp_pos _) (Real.exp_pos _) hNt (hMnon _) (by norm_num)
    (mul_nonneg hH.le hr.le) hN hdegree ?_ ?_ ?_
  · intro j
    obtain ⟨hl,hu⟩ := hbin j
    exact ⟨hl,hu.trans (by nlinarith only [hAB,hR])⟩
  · intro z
    exact htransfer q ξ (h z) (aux z) r s hr hs htransscale hq hξ
      (fun v v' hv hv' => (hmap z v v' hv hv').2) ω
  · intro i
    exact_mod_cast hbinmul (dist (q i) x)
  · linarith only [hlarge]
  · dsimp only [Etot] at hsmall
    nlinarith only [hsmall]
end CannonCapacity
end
namespace CannonCapacity
open Set Finset
open scoped Classical
lemma clip_mem {a b x : ℝ} (hab : a ≤ b) : clip a b x ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
lemma positive_clip_endpoints {a b l u : ℝ} (hab : a < b)
    (hlen : 0 < clip a b u-clip a b l) : l < b ∧ a < u := by
  constructor
  · by_contra hh
    have hbl : b ≤ l := le_of_not_gt hh
    have hclip : clip a b l = b := by simp only [clip,min_eq_left hbl,max_eq_right hab.le]
    rw [hclip] at hlen
    linarith only [hlen,(clip_mem (x := u) hab.le).2]
  · by_contra hh
    have hua : u ≤ a := le_of_not_gt hh
    have hclip : clip a b u = a := by
      simp only [clip,min_eq_right (hua.trans hab.le),max_eq_left hua]
    rw [hclip] at hlen
    linarith only [hlen,(clip_mem (x := l) hab.le).1]
lemma exists_wide_active_range {ι : Type*} [Fintype ι]
    (lo hi : ι → ℝ) (active : ι → Prop) (a b w : ℝ) (hab : a < b)
    (hlohi : ∀ i, lo i ≤ hi i) (hw : 0 ≤ w)
    (hcard : (Fintype.card ι : ℝ)*w < b-a)
    (hcover : ∀ s ∈ Ioo a b, ∃ i, active i ∧ s ∈ Icc (lo i) (hi i)) :
    ∃ i, active i ∧ w ≤ clip a b (hi i)-clip a b (lo i) := by
  classical
  have hh := CannonAnnular.weighted_open_interval_cover
    (fun i => clip a b (lo i)) (fun i => clip a b (hi i))
    (fun i => if active i then (1:ℝ) else 0) a b 1 hab.le
    (fun i => clip_mono a b (hlohi i)) (fun i => by split_ifs <;> norm_num) (by
      intro s hs
      obtain ⟨i,hai,his⟩ := hcover s hs
      calc
        1 = (Icc (clip a b (lo i)) (clip a b (hi i))).indicator
            (fun _ : ℝ => if active i then (1:ℝ) else 0) s := by
          rw [indicator_of_mem ((mem_clipped_iff hs).mpr his),if_pos hai]
        _ ≤ ∑ j, (Icc (clip a b (lo j)) (clip a b (hi j))).indicator
            (fun _ : ℝ => if active j then (1:ℝ) else 0) s := by
          apply single_le_sum _ (mem_univ i)
          intro j _
          apply Set.indicator_nonneg
          intro _ _
          split_ifs <;> norm_num)
  simp only [one_mul] at hh
  by_contra hn
  have hbound : (∑ i, (if active i then (1:ℝ) else 0)*
      (clip a b (hi i)-clip a b (lo i))) ≤ (Fintype.card ι : ℝ)*w := by
    calc
      _ ≤ ∑ _i : ι, w := by
        apply sum_le_sum
        intro i _
        by_cases ha : active i
        · rw [if_pos ha,one_mul]
          exact le_of_lt (lt_of_not_ge (fun hh => hn ⟨i,ha,hh⟩))
        · simp only [if_neg ha,zero_mul]
          exact hw
      _ = _ := by simp
  linarith only [hh,hbound,hcard]
lemma small_outer_lower_end {a b l u : ℝ} (hab : a < b)
    (hl : l ≤ a+(b-a)/4)
    (hsmall : clip a b u-clip a b l < (b-a)/8) : u < a+3*(b-a)/8 := by
  by_contra hu
  have htarget : a+3*(b-a)/8 ≤ u := le_of_not_gt hu
  have hcL : clip a b l ≤ a+(b-a)/4 :=
    max_le (by linarith only [hab]) ((min_le_right _ _).trans hl)
  have hcU : a+3*(b-a)/8 ≤ clip a b u :=
    (le_min (by linarith only [hab]) htarget).trans (le_max_right _ _)
  linarith only [hsmall,hcL,hcU]
lemma small_outer_upper_start {a b l u : ℝ} (hab : a < b)
    (hu : a+3*(b-a)/4 ≤ u)
    (hsmall : clip a b u-clip a b l < (b-a)/8) : a+5*(b-a)/8 < l := by
  by_contra hl
  have htarget : l ≤ a+5*(b-a)/8 := le_of_not_gt hl
  have hcL : clip a b l ≤ a+5*(b-a)/8 :=
    max_le (by linarith only [hab]) ((min_le_right _ _).trans htarget)
  have hcU : a+3*(b-a)/4 ≤ clip a b u :=
    (le_min (by linarith only [hab]) hu).trans (le_max_right _ _)
  linarith only [hsmall,hcL,hcU]
theorem bad_node_large_range {ι : Type*} [Fintype ι]
    (li ui lo uo : ι → ℝ) (near : ι → Prop) (a b κ : ℝ)
    (hab : a < b) (hκ : 0 < κ) (hcount : (Fintype.card ι : ℝ)*κ ≤ 1/8)
    (hinner : ∀ i, li i ≤ ui i) (hlo : ∀ i, lo i ≤ li i) (huo : ∀ i, ui i ≤ uo i)
    (hcover : ∀ s ∈ Ioo a b, ∃ i, near i ∧ s ∈ Icc (li i) (ui i))
    (hbad : ¬ ∃ i j,
      κ*(b-a) ≤ clip a (a+(b-a)/4) (ui i)-clip a (a+(b-a)/4) (li i) ∧
      κ*(b-a) ≤ clip (a+3*(b-a)/4) b (ui j)-clip (a+3*(b-a)/4) b (li j) ∧
      uo i+(b-a)/4 ≤ lo j) :
    ∃ i, near i ∧ (b-a)/8 ≤ clip a b (uo i)-clip a b (lo i) := by
  have hΔ : 0 < b-a := sub_pos.mpr hab
  have hw : 0 < κ*(b-a) := mul_pos hκ hΔ
  have hcount' : (Fintype.card ι : ℝ)*(κ*(b-a)) ≤ (b-a)/8 := by nlinarith only [hcount,hΔ]
  obtain ⟨i,hni,hwi⟩ := exists_wide_active_range li ui near a (a+(b-a)/4) (κ*(b-a))
    (by linarith only [hab]) hinner hw.le (by linarith only [hcount',hΔ]) (by
      intro s hs
      apply hcover s
      exact ⟨hs.1,by linarith only [hs.2,hab]⟩)
  obtain ⟨j,hnj,hwj⟩ := exists_wide_active_range li ui near (a+3*(b-a)/4) b (κ*(b-a))
    (by linarith only [hab]) hinner hw.le (by linarith only [hcount',hΔ]) (by
      intro s hs
      apply hcover s
      exact ⟨by linarith only [hs.1,hab],hs.2⟩)
  by_contra hn
  have hsi : clip a b (uo i)-clip a b (lo i) < (b-a)/8 :=
    lt_of_not_ge (fun h => hn ⟨i,hni,h⟩)
  have hsj : clip a b (uo j)-clip a b (lo j) < (b-a)/8 :=
    lt_of_not_ge (fun h => hn ⟨j,hnj,h⟩)
  have hiend := (positive_clip_endpoints (by linarith only [hab]) (hw.trans_le hwi)).1
  have hjstart := (positive_clip_endpoints (by linarith only [hab]) (hw.trans_le hwj)).2
  have he := small_outer_lower_end hab ((hlo i).trans hiend.le) hsi
  have hs := small_outer_upper_start hab (hjstart.le.trans (huo j)) hsj
  exact hbad ⟨i,j,hwi,hwj,by linarith only [he,hs]⟩
end CannonCapacity
namespace CannonCapacity
open Set Metric Finset
open scoped Classical
theorem node_radial_cover {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]
    (q : ι → X) (x : X) (Ω : Set X) (f : X → ℝ) (K : ℝ → Set X)
    (li ui : ι → ℝ) (a b A B R r rad : ℝ)
    (hR : 0 < R) (hr : 0 ≤ r) (hA : 0 ≤ A) (hrad : A*R ≤ rad ∧ rad ≤ B*R)
    (hnet : ∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B+1)*R → ∃ i, dist (q i) v ≤ r)
    (hΩ : ∀ v, dist v x ≤ (B+1)*R → v ∈ Ω)
    (hK : ∀ t ∈ Ioo a b, IsPreconnected (K t))
    (hinner : ∀ t ∈ Ioo a b, ∃ y ∈ K t, dist y x ≤ A*R)
    (hdiam : ∀ t ∈ Ioo a b, 2*B*R < diam (K t))
    (hlevel : ∀ t ∈ Ioo a b, ∀ v ∈ K t, v ∈ Ω → f v=t)
    (hrange : ∀ i v, v ∈ Ω → dist v (q i) ≤ 2*r → f v ∈ Icc (li i) (ui i)) :
    ∀ t ∈ Ioo a b, ∃ i, |dist (q i) x-rad| ≤ r ∧ t ∈ Icc (li i) (ui i) := by
  intro t ht
  obtain ⟨w,hw,hwr⟩ := level_radial_hit x (K t) (hK t ht)
    ((mul_nonneg hA hR.le).trans hrad.1)
    (by obtain ⟨y,hy,hyD⟩ := hinner t ht; exact ⟨y,hy,hyD.trans hrad.1⟩)
    (by nlinarith only [hdiam t ht,hrad.2])
  obtain ⟨i,hi⟩ := hnet w (by rw [hwr]; nlinarith only [hrad.1,hR])
    (by rw [hwr]; nlinarith only [hrad.2,hR])
  have hwΩ := hΩ w (by rw [hwr]; nlinarith only [hrad.2,hR])
  refine ⟨i,?_,?_⟩
  · rw [← hwr]
    exact (abs_dist_sub_le (q i) w x).trans hi
  · rw [← hlevel t ht w hw hwΩ]
    apply hrange i w hwΩ
    rw [dist_comm]
    linarith only [hi,hr]
theorem bad_node_many_children {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]
    (q : ι → X) (x : X) (li ui lo uo t : ι → ℝ) (a b κ A B R r H : ℝ)
    (hab : a < b) (hκ : 0 < κ) (hcount : (Fintype.card ι:ℝ)*κ ≤ 1/8)
    (hR : 0 < R) (hr : 0 < r) (hH : 0 < H) (hAB : A+2 ≤ B)
    (hscale : 2*((H+3)*r) ≤ R)
    (hinner : ∀ i, li i ≤ ui i) (hlo : ∀ i, lo i ≤ li i) (huo : ∀ i, ui i ≤ uo i)
    (hlen : ∀ i, clip a b (uo i)-clip a b (lo i) = (b-a)*t i)
    (hcover : ∀ rad, A*R ≤ rad → rad ≤ B*R → ∀ s ∈ Ioo a b,
      ∃ i, |dist (q i) x-rad| ≤ r ∧ s ∈ Icc (li i) (ui i))
    (hbad : ¬ ∃ i j,
      κ*(b-a) ≤ clip a (a+(b-a)/4) (ui i)-clip a (a+(b-a)/4) (li i) ∧
      κ*(b-a) ≤ clip (a+3*(b-a)/4) b (ui j)-clip (a+3*(b-a)/4) b (li j) ∧
      uo i+(b-a)/4 ≤ lo j) :
    ∃ S : Finset ι, R/(2*(H+3)*r) ≤ (S.card:ℝ) ∧
      (∀ i ∈ S, 1/8 ≤ t i) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*r < dist (q i) (q j) := by
  classical
  obtain ⟨n,bin,hnb,hbin,hsep,_⟩ := exists_radial_bins A R ((H+3)*r)
    (mul_pos (by linarith) hr) hscale
  have hchoose (z : Fin n) : ∃ i, |dist (q i) x-bin z| ≤ r ∧ 1/8 ≤ t i := by
    obtain ⟨i,hi,ht⟩ := bad_node_large_range li ui lo uo
      (fun i => |dist (q i) x-bin z| ≤ r) a b κ hab hκ hcount hinner hlo huo
      (hcover (bin z) (by nlinarith only [(hbin z).1,hR])
        (by nlinarith only [(hbin z).2,hAB,hR])) hbad
    refine ⟨i,hi,?_⟩
    rw [hlen] at ht
    nlinarith only [ht,hab]
  choose choose hnear ht using hchoose
  have hdist {z w : Fin n} (hzw : z ≠ w) : H*r < dist (q (choose z)) (q (choose w)) := by
    have hz := hnear z
    have hw := hnear w
    have hm := hsep z w hzw
    have hd := abs_dist_sub_le (q (choose z)) (q (choose w)) x
    have htri : |bin z-bin w| ≤ |bin z-dist (q (choose z)) x| +
        |dist (q (choose z)) x-dist (q (choose w)) x| +
        |dist (q (choose w)) x-bin w| := by
      simpa only [Real.dist_eq] using dist_triangle4 (bin z)
        (dist (q (choose z)) x) (dist (q (choose w)) x) (bin w)
    rw [abs_sub_comm (bin z) (dist (q (choose z)) x)] at htri
    nlinarith only [hz,hw,hm,hd,htri,hr]
  have hinj : Function.Injective choose := by
    intro z w hzw
    by_contra hn
    have hd := hdist hn
    rw [hzw,dist_self] at hd
    have hh := mul_pos hH hr
    linarith only [hd,hh]
  refine ⟨univ.image choose,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
    convert hnb using 1; ring
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact ht z
  · intro i hi j hj hij
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    obtain ⟨w,_,rfl⟩ := mem_image.mp hj
    exact hdist (fun hz => hij (congrArg choose hz))
end CannonCapacity
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.PositiveCapacityTransitions ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
section
open Finset Filter Topology
namespace CannonFlow
theorem positive_capacity_transitions {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    {L Q : ℝ} (hL : 0 < L) (hQ : 0 < Q) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hc : 1 ≤ ∑ i ∈ S, min (L*t i) (Q*(t i)^2)) :
    ∃ T : Finset ι, T ⊆ S ∧ (∀ i ∈ T, 0 < t i) ∧ ∃ p : T → ℝ,
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, p i ≤ L*t i) ∧ ∀ i, p i ≤ Q*(t i)^2 := by
  classical
  let T := S.filter (fun i => 0 < t i)
  let cap : ι → ℝ := fun i => min (L*t i) (Q*(t i)^2)
  have hsum : (∑ i : T, cap i) = ∑ i ∈ S, cap i := by
    rw [Finset.sum_coe_sort]
    change (∑ i ∈ S.filter (fun i => 0 < t i), cap i) = ∑ i ∈ S, cap i
    apply sum_subset (filter_subset _ _) (fun i hi hit => ?_)
    have hn : ¬ 0 < t i := fun hh => hit (mem_filter.mpr ⟨hi,hh⟩)
    have hz : t i=0 := le_antisymm (le_of_not_gt hn) (ht i hi)
    simp [cap,hz]
  let Z := ∑ i : T, cap i
  have hZ : 1 ≤ Z := by rw [show Z = _ from hsum]; exact hc
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  refine ⟨T,filter_subset _ _,fun i hi => (mem_filter.mp hi).2,
    fun i => cap i/Z,?_,?_,?_,?_⟩
  · intro i
    have hti := (mem_filter.mp i.property).2
    exact div_pos (lt_min (mul_pos hL hti) (mul_pos hQ (sq_pos_of_pos hti))) hZpos
  · rw [← Finset.sum_div]
    exact div_self hZpos.ne'
  · intro i
    have hti := (mem_filter.mp i.property).2
    have hcap : 0 ≤ cap i := le_min (mul_nonneg hL.le hti.le) (mul_nonneg hQ.le (sq_nonneg _))
    have hh : cap i/Z ≤ cap i := (div_le_iff₀ hZpos).mpr (by nlinarith only [hZ,hcap])
    exact hh.trans (min_le_left _ _)
  · intro i
    have hti := (mem_filter.mp i.property).2
    have hcap : 0 ≤ cap i := le_min (mul_nonneg hL.le hti.le) (mul_nonneg hQ.le (sq_nonneg _))
    have hh : cap i/Z ≤ cap i := (div_le_iff₀ hZpos).mpr (by nlinarith only [hZ,hcap])
    exact hh.trans (min_le_right _ _)
theorem uniform_bad_transitions {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    {L Q : ℝ} (hL : 0 < L) (hQ : 0 < Q)
    (ht : ∀ i ∈ S, (1:ℝ)/8 ≤ t i)
    (hcardL : 8 ≤ L*(S.card:ℝ)) (hcardQ : 64 ≤ Q*(S.card:ℝ)) :
    ∃ p : S → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, p i ≤ L*t i) ∧ ∀ i, p i ≤ Q*(t i)^2 := by
  classical
  have hcard : 0 < (S.card:ℝ) := by
    have hc : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
    by_contra hn
    have hz : (S.card:ℝ)=0 := le_antisymm (le_of_not_gt hn) hc
    rw [hz,mul_zero] at hcardL
    norm_num at hcardL
  refine ⟨fun _ => 1/(S.card:ℝ),fun _ => div_pos zero_lt_one hcard,?_,?_,?_⟩
  · simp only [sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
    exact mul_div_cancel₀ 1 hcard.ne'
  · intro i
    apply (div_le_iff₀ hcard).mpr
    have hh := mul_le_mul_of_nonneg_right (ht i i.property)
      (mul_nonneg hL.le hcard.le)
    nlinarith only [hh,hcardL]
  · intro i
    apply (div_le_iff₀ hcard).mpr
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) (ht i i.property) 2
    have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg hQ.le hcard.le)
    nlinarith only [hh',hcardQ]
end CannonFlow
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.GoodCandidates ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
namespace CannonFlow
open CannonCapacity Filter Topology Finset
theorem eventually_bad_transition_thresholds (qdim : ℕ) (ell H : ℝ)
    (hell : 0 < ell) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℝ,
      Real.exp ((160*(qdim+1):ℝ)*ell*n)/(2*(H+3)) ≤ N →
      8 ≤ Real.exp (-ell*n)*N ∧
      64 ≤ Real.exp (-((80*(qdim+1):ℝ)*ell*n))*N := by
  have hq : (0:ℝ) ≤ qdim := Nat.cast_nonneg _
  have h₁ := eventually_exp_domination ell ((160*(qdim+1):ℝ)*ell) (16*(H+3))
    (by nlinarith only [hell,hq])
  have h₂ := eventually_exp_domination ((80*(qdim+1):ℝ)*ell)
    ((160*(qdim+1):ℝ)*ell) (128*(H+3)) (by nlinarith only [hell,hq])
  filter_upwards [h₁,h₂] with n hn₁ hn₂
  intro N hN
  have hden : 0 < 2*(H+3) := by linarith only [hH]
  have hb := (div_le_iff₀ hden).mp hN
  have hprod (a : ℝ) : Real.exp (-(a*n))*Real.exp (a*n)=1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  constructor
  · have hN' : 8*Real.exp (ell*n) ≤ N := by nlinarith only [hb,hn₁,hden]
    have hh := mul_le_mul_of_nonneg_left hN' (Real.exp_pos (-(ell*n))).le
    rw [show Real.exp (-(ell*n))*(8*Real.exp (ell*n)) =
      8*(Real.exp (-(ell*n))*Real.exp (ell*n)) by ring,hprod, mul_one] at hh
    simpa only [neg_mul] using hh
  · have hN' : 64*Real.exp ((80*(qdim+1):ℝ)*ell*n) ≤ N := by
      nlinarith only [hb,hn₂,hden]
    have hh := mul_le_mul_of_nonneg_left hN'
      (Real.exp_pos (-(((80*(qdim+1):ℝ)*ell)*n))).le
    rw [show Real.exp (-(((80*(qdim+1):ℝ)*ell)*n)) *
        (64*Real.exp (((80*(qdim+1):ℝ)*ell)*n)) =
      64*(Real.exp (-(((80*(qdim+1):ℝ)*ell)*n))*Real.exp (((80*(qdim+1):ℝ)*ell)*n)) by ring,
      hprod,mul_one] at hh
    exact hh
end CannonFlow
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow
open scoped Classical
public def GoodCandidates {ι : Type*} (li ui lo uo : ι → ℝ) (a b κ : ℝ) : Prop :=
  ∃ i j,
    κ*(b-a) ≤ clip a (a+(b-a)/4) (ui i)-clip a (a+(b-a)/4) (li i) ∧
    κ*(b-a) ≤ clip (a+3*(b-a)/4) b (ui j)-clip (a+3*(b-a)/4) b (li j) ∧
    uo i+(b-a)/4 ≤ lo j
lemma fraction_clip {a b l u : ℝ} (hab : a < b) (hlu : l ≤ u) :
    clip a b u-clip a b l = (b-a)*fraction a b l u := by
  rw [clip_difference hab.le hlu]
  unfold fraction childUpper childLower
  exact (mul_div_cancel₀ _ (sub_pos.mpr hab).ne').symm
theorem candidate_subdivision {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]
    (q : ι → X) (x : X) (li ui lo uo : ι → ℝ)
    (a b κ A B R r H L Qg Qb : ℝ)
    (hab : a < b) (hκ : 0 < κ) (hcount : (Fintype.card ι:ℝ)*κ ≤ 1/8)
    (hR : 0 < R) (hr : 0 < r) (hH : 0 < H) (hAB : A+2 ≤ B)
    (hscale : 2*((H+3)*r) ≤ R)
    (hinner : ∀ i, li i ≤ ui i) (hlo : ∀ i, lo i ≤ li i) (huo : ∀ i, ui i ≤ uo i)
    (hcover : ∀ rad, A*R ≤ rad → rad ≤ B*R → ∀ s ∈ Ioo a b,
      ∃ i, |dist (q i) x-rad| ≤ r ∧ s ∈ Icc (li i) (ui i))
    (hL : 0 < L) (hQg : 0 < Qg) (hQb : 0 < Qb)
    (hcardL : 8 ≤ L*(R/(2*(H+3)*r)))
    (hcardQ : 64 ≤ Qb*(R/(2*(H+3)*r)))
    (hcap : ∃ S : Finset ι,
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*r < dist (q i) (q j)) ∧
      1 ≤ ∑ i ∈ S, min (L*fraction a b (lo i) (uo i))
        (Qg*(fraction a b (lo i) (uo i))^2)) :
    ∃ S : Finset ι, (∀ i ∈ S, 0 < fraction a b (lo i) (uo i)) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*r < dist (q i) (q j)) ∧
      ∃ p : S → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, p i ≤ L*fraction a b (lo i) (uo i)) ∧
      ∀ i, p i ≤ (if GoodCandidates li ui lo uo a b κ then Qg else Qb)*
        (fraction a b (lo i) (uo i))^2 := by
  classical
  let t := fun i => fraction a b (lo i) (uo i)
  by_cases hg : GoodCandidates li ui lo uo a b κ
  · obtain ⟨S,hsep,hS⟩ := hcap
    obtain ⟨T,hTS,hT,p,hp,hsum,hl,hq⟩ := positive_capacity_transitions S t hL hQg
      (fun _ _ => fraction_nonneg hab) hS
    exact ⟨T,hT,fun i hi j hj hij => hsep i (hTS hi) j (hTS hj) hij,
      p,hp,hsum,hl,fun i => by simpa only [if_pos hg] using hq i⟩
  · obtain ⟨S,hcard,ht,hsep⟩ := bad_node_many_children q x li ui lo uo t a b κ A B R r H
      hab hκ hcount hR hr hH hAB hscale hinner hlo huo
      (fun i => fraction_clip hab ((hlo i).trans ((hinner i).trans (huo i)))) hcover hg
    obtain ⟨p,hp,hsum,hl,hq⟩ := uniform_bad_transitions S t hL hQb ht
      (hcardL.trans (mul_le_mul_of_nonneg_left hcard hL.le))
      (hcardQ.trans (mul_le_mul_of_nonneg_left hcard hQb.le))
    exact ⟨S,fun i hi => lt_of_lt_of_le (by norm_num) (ht i hi),hsep,
      p,hp,hsum,hl,fun i => by simpa only [if_neg hg] using hq i⟩
end CannonNode
namespace CannonNode
open Set Metric Finset CannonCapacity CannonFlow CannonPacking CannonAnnular Filter Topology
open scoped Classical
theorem uniform_literal_subdivision {X : Type*} [MetricSpace X] [ProperSpace X]
    [LocallyPathConnectedSpace X] (qdim : ℕ) (CP A B₀ H c₀ C c d₀ ell : ℝ)
    (hpack : PolynomialPacking (X:=X) qdim CP) (hCP : 0 ≤ CP)
    (hA : 1 ≤ A) (hAB : A+3 ≤ B₀) (hH : 0 < H) (hc₀ : 2 ≤ c₀)
    (hC : 0 ≤ C) (hc : 0 < c) (hdc : d₀ ≤ c) (hell : 0 < ell)
    (M : ℕ → ℝ) (hMnon : ∀ j, 0 ≤ M j)
    (hM : ∀ lam : ℝ, 1 < lam → ∃ C : ℝ, 0 < C ∧ ∀ j, M j ≤ C*lam^j) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι ζ δ : Type*} [Fintype ι] [Fintype ζ] [Fintype δ]
      (q : ι → X) (aux : ζ → X) (ξ : δ → X) (h : ζ → X ≃ₜ X)
      (x : X) (Ω : Set X) (f : X → ℝ) (K : ℝ → Set X) (a b κ R r s : ℝ),
      a < b → 0 < κ → (Fintype.card ι:ℝ)*κ ≤ 1/8 →
      0 < R → 0 < r → 0 < s → r ≤ s → s ≤ R/4 →
      c₀*r ≤ R → 2*((H+3)*r) ≤ R →
      (B₀+1)*R ≤ 1 → max H 1*r ≤ 1 → 3*s ≤ 1 →
      max (C+2) (max c 1)*(r/s) ≤ 1 →
      R/s = Real.exp (2*ell*n) → R/r = Real.exp ((160*(qdim+1):ℝ)*ell*n) →
      (∀ i, dist (q i) x ≤ (B₀+1)*R) →
      (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
      (∀ i j, i ≠ j → s ≤ dist (aux i) (aux j)) →
      (∀ i j, i ≠ j → r/s ≤ dist (ξ i) (ξ j)) →
      (∀ z, dist x (aux z) ≤ (B₀+1)*R) →
      (∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B₀+1)*R → ∃ i, dist (q i) v ≤ r) →
      (∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B₀+1)*R → ∃ z, dist v (aux z) ≤ s) →
      (∀ v, dist v x ≤ (B₀+2)*R → v ∈ Ω) → ContinuousOn f Ω →
      (∀ v ∈ Ioo a b, IsPreconnected (K v)) →
      (∀ v ∈ Ioo a b, ∃ y ∈ K v, dist y x ≤ A*R) →
      (∀ v ∈ Ioo a b, 2*B₀*R < diam (K v)) →
      (∀ v ∈ Ioo a b, ∀ y ∈ K v, y ∈ Ω → f y=v) →
      (∀ z v v', dist v (aux z) ≤ 3*s → dist v' (aux z) ≤ 3*s →
        dist (h z v) (h z v') ≤ C/s*dist v v' ∧ c/s*dist v v' ≤ dist (h z v) (h z v')) →
      ∀ ω : δ → ℝ, MacroscopicAdmissible ξ (r/s) d₀ ω →
      (∑ i, (ω i)^2) ≤ M ((160*(qdim+1)-2)*n) →
      let lo := fun i => lower f (q i) (c₀*r)
      let uo := fun i => upper f (q i) (c₀*r)
      let li := fun i => lower f (q i) (2*r)
      let ui := fun i => upper f (q i) (2*r)
      ∃ S : Finset ι, (∀ i ∈ S, 0 < fraction a b (lo i) (uo i)) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → H*r < dist (q i) (q j)) ∧
        ∃ p : S → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, p i ≤ Real.exp (-ell*n)*fraction a b (lo i) (uo i)) ∧
        ∀ i, p i ≤ (if GoodCandidates li ui lo uo a b κ
          then Real.exp (8*(qdim+1)*ell*n) else Real.exp (-((80*(qdim+1):ℝ)*ell*n)))*
          (fraction a b (lo i) (uo i))^2 := by
  have hcap := uniform_separated_capacity qdim CP A B₀ H C c d₀ ell
    hpack hCP hA hAB hH hC hc hdc hell M hMnon hM
  have hbad := eventually_bad_transition_thresholds qdim ell H hell hH
  filter_upwards [hcap,hbad] with n hn hnb
  intro ι ζ δ _ _ _ q aux ξ h x Ω f K a b κ R r s hab hκ hcount hR hr hs hrs hsR
    hsmall hsparse hrad hdegscale hauxscale htransscale hratio hratioR
    hqloc hq haux hξ hauxloc hnet hauxnet hΩ hf hK hinner hdiam hlevel hmap ω hω hωmass
  dsimp only
  let lo := fun i => lower f (q i) (c₀*r)
  let uo := fun i => upper f (q i) (c₀*r)
  let li := fun i => lower f (q i) (2*r)
  let ui := fun i => upper f (q i) (2*r)
  let t := fun i => fraction a b (lo i) (uo i)
  have hr₂ : 0 ≤ 2*r := by positivity
  have hro : 0 ≤ c₀*r := mul_nonneg (by linarith only [hc₀]) hr.le
  have hsub (i : ι) : closedBall (q i) (2*r) ⊆ closedBall (q i) (c₀*r) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hc₀ hr.le)
  have hloc (i : ι) : closedBall (q i) (c₀*r) ⊆ Ω := by
    intro v hv
    have hvd := mem_closedBall.mp hv
    have hd := dist_triangle v (q i) x
    exact hΩ v (by nlinarith only [hd,hvd,hqloc i,hsmall])
  have hfo (i : ι) := hf.mono (hloc i)
  have hfi (i : ι) := (hfo i).mono (hsub i)
  have hlohi (i : ι) : lo i ≤ uo i := lower_le_upper hro (hfo i)
  have hliui (i : ι) : li i ≤ ui i := lower_le_upper hr₂ (hfi i)
  have hcontain (i : ι) : lo i ≤ li i ∧ ui i ≤ uo i :=
    ball_range_mono hr₂ (mul_le_mul_of_nonneg_right hc₀ hr.le) (hfo i)
  have hlen (i : ι) : clip a b (uo i)-clip a b (lo i) = (b-a)*t i :=
    fraction_clip hab (hlohi i)
  have hout (i : ι) (v : X) (_hvΩ : v ∈ Ω) (hv : dist v (q i) ≤ 2*r) :
      f v ∈ Icc (lo i) (uo i) := ball_range (hfo i) (hsub i (mem_closedBall.mpr hv))
  have hin (i : ι) (v : X) (_hvΩ : v ∈ Ω) (hv : dist v (q i) ≤ 2*r) :
      f v ∈ Icc (li i) (ui i) := ball_range (hfi i) (mem_closedBall.mpr hv)
  have hcapnode := hn q aux ξ h x Ω f K lo uo t a b R r s hab hR hr hs hrs hsR
    hrad hdegscale hauxscale htransscale hratio hq haux hξ hauxloc hnet hauxnet hΩ
    hK hinner hdiam hlevel hlohi (fun _ => fraction_nonneg hab) hlen hout hmap ω hω hωmass
  have hcover (rad : ℝ) (hl : A*R ≤ rad) (hu : rad ≤ B₀*R) :=
    node_radial_cover q x Ω f K li ui a b A B₀ R r rad hR hr.le
      (by linarith only [hA]) ⟨hl,hu⟩ hnet
      (fun v hv => hΩ v (by nlinarith only [hv,hR])) hK hinner hdiam hlevel hin
  have hb := hnb (R/(2*(H+3)*r)) (by
    rw [← hratioR]
    exact le_of_eq (by field_simp))
  exact candidate_subdivision q x li ui lo uo a b κ A B₀ R r H
    (Real.exp (-ell*n)) (Real.exp (8*(qdim+1)*ell*n)) (Real.exp (-((80*(qdim+1):ℝ)*ell*n)))
    hab hκ hcount hR hr hH (by linarith only [hAB]) hsparse hliui
    (fun i => (hcontain i).1) (fun i => (hcontain i).2) hcover
    (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) hb.1 hb.2 hcapnode
end CannonNode
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.AnnularNet ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
open Set Metric
open scoped NNReal ENNReal
namespace CannonNode
open Set Metric
theorem annular_net {X : Type*} [MetricSpace X] [CompactSpace X]
    (x : X) (A B R r : ℝ) (hr : 0 < r) :
    ∃ T : Finset X,
      (∀ y ∈ T, (A-1)*R ≤ dist y x ∧ dist y x ≤ (B+1)*R) ∧
      (∀ y ∈ T, ∀ z ∈ T, y ≠ z → r ≤ dist y z) ∧
      (∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B+1)*R →
        ∃ y ∈ T, dist v y ≤ r) := by
  let W := {v : X | (A-1)*R ≤ dist v x ∧ dist v x ≤ (B+1)*R}
  obtain ⟨T,hT,hsep,hcover⟩ := CannonNet.exists_finite_separated_net W
    (isCompact_univ.totallyBounded.subset (subset_univ W)) r hr
  exact ⟨T,fun y hy => hT hy,hsep,fun v hl hu => hcover v ⟨hl,hu⟩⟩
end CannonNode
end
end
end
end
end
end
end
end
end
end
end
end
end
-- === MOD: OAI.Geometry.Cannon.Flows.Node ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
namespace CannonNode
open Set Metric
public structure SourceNode {X : Type*} [MetricSpace X] (f : X → ℝ) (x₀ : X)
    (ε ell c₀ B : ℝ) (kmin : ℕ) where
  center : X
  depth : ℕ
  lowerDepth : kmin ≤ depth
  a : ℝ
  b : ℝ
  apos : 0 < a
  ab : a < b
  bone : b < 1
  straddle : lower f center (c₀*radius ell depth) ≤ a ∧
    b ≤ upper f center (c₀*radius ell depth)
  reserve : dist center x₀+2*B*radius ell depth ≤ ε
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ B : ℝ} {kmin : ℕ}
namespace SourceNode
public def length (v : SourceNode f x₀ ε ell c₀ B kmin) : ℝ := v.b-v.a
lemma length_pos (v : SourceNode f x₀ ε ell c₀ B kmin) : 0 < v.length := sub_pos.mpr v.ab
public def child (v : SourceNode f x₀ ε ell c₀ B kmin) (D : ℕ) (y : X)
    (hB : 0 ≤ B) (hθ : radius ell D ≤ 1/2)
    (hy : dist y v.center ≤ B*radius ell v.depth)
    (ht : 0 < fraction v.a v.b (lower f y (c₀*radius ell (v.depth+D)))
      (upper f y (c₀*radius ell (v.depth+D)))) :
    SourceNode f x₀ ε ell c₀ B kmin where
  center := y
  depth := v.depth+D
  lowerDepth := v.lowerDepth.trans (Nat.le_add_right _ _)
  a := childLower v.a (lower f y (c₀*radius ell (v.depth+D)))
  b := childUpper v.b (upper f y (c₀*radius ell (v.depth+D)))
  apos := v.apos.trans_le (le_max_left _ _)
  ab := (fraction_pos_iff v.ab).mp ht
  bone := (min_le_left _ _).trans_lt v.bone
  straddle := ⟨le_max_right _ _,min_le_right _ _⟩
  reserve := by
    have hR := radius_pos ell v.depth
    have htR := mul_le_mul_of_nonneg_right hθ hR.le
    have hB' := mul_le_mul_of_nonneg_left htR (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB)
    have htri := dist_triangle y v.center x₀
    rw [radius_add]
    nlinarith only [v.reserve,hy,htri,hB']
lemma child_length (v : SourceNode f x₀ ε ell c₀ B kmin) (D : ℕ) (y : X)
    (hB : 0 ≤ B) (hθ : radius ell D ≤ 1/2)
    (hy : dist y v.center ≤ B*radius ell v.depth)
    (ht : 0 < fraction v.a v.b (lower f y (c₀*radius ell (v.depth+D)))
      (upper f y (c₀*radius ell (v.depth+D)))) :
    (v.child D y hB hθ hy ht).length = v.length *
      fraction v.a v.b (lower f y (c₀*radius ell (v.depth+D)))
        (upper f y (c₀*radius ell (v.depth+D))) := by
  exact positive_child_length v.ab ht
lemma center_mem (v : SourceNode f x₀ ε ell c₀ B kmin) (hB : 0 ≤ B) :
    v.center ∈ closedBall x₀ ε := by
  have hh : 0 ≤ 2*B*radius ell v.depth := mul_nonneg (mul_nonneg (by norm_num) hB) (radius_pos ell v.depth).le
  exact mem_closedBall.mpr (by linarith only [v.reserve,hh])
lemma root (k : ℕ) (hk : kmin ≤ k) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) (hb : b < 1)
    (hs : lower f x₀ (c₀*radius ell k) ≤ a ∧ b ≤ upper f x₀ (c₀*radius ell k))
    (hroom : 2*B*radius ell k ≤ ε) :
    Nonempty (SourceNode f x₀ ε ell c₀ B kmin) :=
  ⟨⟨x₀,k,hk,a,b,ha,hab,hb,hs,by simpa only [dist_self,zero_add] using hroom⟩⟩
end SourceNode
end CannonNode
end
section
open Set Metric
namespace CannonMagnification
public def Expansion {X : Type*} [MetricSpace X] (h : X ≃ₜ X) (x : X)
    (r C L : ℝ) : Prop :=
  ∀ y z,
    dist (h y) (h z) * max r (dist x y) * max r (dist x z) ≤ C*r*dist y z ∧
    r*dist y z ≤ L*dist (h y) (h z) * max r (dist x y) * max r (dist x z)
lemma expansion_ball_bounds {X : Type*} [MetricSpace X] (h : X ≃ₜ X)
    (x : X) (r C L B : ℝ) (hr : 0 < r) (hL : 0 < L) (hB : 1 ≤ B)
    (hexp : Expansion h x r C L) (y z : X)
    (hy : dist y x ≤ B*r) (hz : dist z x ≤ B*r) :
    dist (h y) (h z) ≤ C/r*dist y z ∧
      (1/(L*B^2))/r*dist y z ≤ dist (h y) (h z) := by
  have hE : 0 ≤ dist (h y) (h z) := dist_nonneg
  have hBr : r ≤ B*r := by nlinarith
  have hby : max r (dist x y) ≤ B*r := max_le hBr (by simpa only [dist_comm] using hy)
  have hbz : max r (dist x z) ≤ B*r := max_le hBr (by simpa only [dist_comm] using hz)
  have hmy : 0 ≤ max r (dist x y) := hr.le.trans (le_max_left _ _)
  have hmz : 0 ≤ max r (dist x z) := hr.le.trans (le_max_left _ _)
  have h₁ : dist (h y) (h z)*r*r ≤ C*r*dist y z := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) hE)
      (le_max_left _ _) hr.le (mul_nonneg hE hmy)).trans (hexp y z).1
  have h₂ : r*dist y z ≤ L*dist (h y) (h z)*(B*r)*(B*r) := by
    exact (hexp y z).2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hby (mul_nonneg hL.le hE))
      hbz hmz (by positivity))
  constructor
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    have hh : (dist (h y) (h z)*r)*r ≤ (C*dist y z)*r := by nlinarith [h₁]
    exact (mul_le_mul_iff_left₀ hr).mp hh
  · have hden : 0 < L*B^2*r := mul_pos (mul_pos hL (sq_pos_of_pos (zero_lt_one.trans_le hB))) hr
    have hraw : dist y z ≤ dist (h y) (h z)*(L*B^2*r) := by
      apply (mul_le_mul_iff_left₀ hr).mp
      nlinarith [h₂]
    have hdiv : dist y z/(L*B^2*r) ≤ dist (h y) (h z) := (div_le_iff₀ hden).mpr hraw
    convert hdiv using 1; ring
end CannonMagnification
end
section
open Set Metric
namespace CannonNode
open Set Metric
theorem node_level_hits {X : Type*} [MetricSpace X] [ProperSpace X]
    (f : X → ℝ) (Ω : Set X) (K : ℝ → Set X) (x : X) (R c₀ L a b : ℝ)
    (hR : 0 < R) (hc₀ : 0 < c₀) (hL : 1 ≤ L)
    (hf : ContinuousOn f Ω) (hloc : closedBall x (L*c₀*R) ⊆ Ω)
    (hnode : lower f x (c₀*R) ≤ a ∧ b ≤ upper f x (c₀*R))
    (hpaths : ∀ u v, u ∈ closedBall x (c₀*R) → v ∈ closedBall x (c₀*R) →
      JoinedIn (ball x (L*c₀*R)) u v)
    (hhit : ∀ t ∈ Ioo a b, ∀ u v, ∀ p : Path u v, Set.range p ⊆ Ω →
      f u < t → t < f v → (K t ∩ Set.range p).Nonempty) :
    ∀ t ∈ Ioo a b, ∃ y ∈ K t, dist y x ≤ L*c₀*R := by
  have hsub : closedBall x (c₀*R) ⊆ closedBall x (L*c₀*R) :=
    closedBall_subset_closedBall (by nlinarith only [hL,mul_pos hc₀ hR])
  obtain ⟨⟨u,hu,huv⟩,⟨v,hv,hvv⟩⟩ := ball_extrema (mul_pos hc₀ hR).le (hf.mono (hsub.trans hloc))
  obtain ⟨p,hp⟩ := hpaths u v hu hv
  have hpΩ : range p ⊆ Ω := by
    rintro _ ⟨t,rfl⟩
    exact hloc (ball_subset_closedBall (hp t))
  intro t ht
  have hu' : f u < t := by rw [huv]; exact hnode.1.trans_lt ht.1
  have hv' : t < f v := by rw [hvv]; exact ht.2.trans_le hnode.2
  obtain ⟨z,hz,⟨s,rfl⟩⟩ := hhit t ht u v p hpΩ hu' hv'
  exact ⟨p s,hz,(mem_ball.mp (hp s)).le⟩
lemma exists_node_interval {X : Type*} [MetricSpace X] [ProperSpace X]
    (f : X → ℝ) (x : X) (r : ℝ) (hr : 0 ≤ r)
    (hf : ContinuousOn f (closedBall x r))
    (hunit : ∀ y ∈ closedBall x r, f y ∈ Icc (0:ℝ) 1)
    (hvar : ∃ y ∈ closedBall x r, ∃ z ∈ closedBall x r, f y ≠ f z) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ lower f x r < a ∧ b < upper f x r := by
  obtain ⟨⟨v,hv,hvv⟩,⟨w,hw,hww⟩⟩ := ball_extrema hr hf
  have hlu : lower f x r < upper f x r := by
    obtain ⟨y,hy,z,hz,hneq⟩ := hvar
    have hylu := ball_range hf hy
    have hzlu := ball_range hf hz
    by_contra hn
    have hh := le_of_not_gt hn
    have hyz : f y=f z := by linarith only [hylu.1,hylu.2,hzlu.1,hzlu.2,hh]
    exact hneq hyz
  have hl : 0 ≤ lower f x r := by rw [← hvv]; exact (hunit v hv).1
  have hu : upper f x r ≤ 1 := by rw [← hww]; exact (hunit w hw).2
  refine ⟨(2*lower f x r+upper f x r)/3,(lower f x r+2*upper f x r)/3,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hlu,hl,hu]
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification
open scoped Classical
public def LiteralGood {X : Type*} [MetricSpace X] (f : X → ℝ) (Y : Finset X)
    (c₀ r a b κ : ℝ) : Prop :=
  GoodCandidates (fun y : Y => lower f y (2*r)) (fun y : Y => upper f y (2*r))
    (fun y : Y => lower f y (c₀*r)) (fun y : Y => upper f y (c₀*r)) a b κ
public def LiteralTransitions {X : Type*} [MetricSpace X] (f : X → ℝ) (Y : Finset X)
    (c₀ r a b κ H L Qg Qb : ℝ) : Prop :=
  ∃ S : Finset Y,
    (∀ y ∈ S, 0 < fraction a b (lower f y (c₀*r)) (upper f y (c₀*r))) ∧
    (∀ y ∈ S, ∀ z ∈ S, y ≠ z → H*r < dist (y:X) z) ∧
    ∃ p : S → ℝ, (∀ y, 0 < p y) ∧ (∑ y, p y = 1) ∧
    (∀ y, p y ≤ L*fraction a b (lower f (y.val:X) (c₀*r)) (upper f (y.val:X) (c₀*r))) ∧
    ∀ y, p y ≤ (if LiteralGood f Y c₀ r a b κ then Qg else Qb)*
      (fraction a b (lower f (y.val:X) (c₀*r)) (upper f (y.val:X) (c₀*r)))^2
lemma candidate_slack {X : Type*} [MetricSpace X] (Q : ℕ) (CP B ell : ℝ)
    (hCP : 0 ≤ CP) (hB : 0 ≤ B) (D : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (Y : Finset X) (R r : ℝ), 0 < r →
      (Y.card:ℝ) ≤ CP*((B+1)*R/r)^Q → R/r=Real.exp (ell*D) →
      (Y.card:ℝ)*κ ≤ 1/8 := by
  let C := CP*(B+1)^Q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let E := Real.exp (ell*D)^Q
  have hE : 0 < E := pow_pos (Real.exp_pos _) _
  let κ := 1/(8*max C 1*E)
  have hmax : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hden : 0 < 8*max C 1*E := by positivity
  refine ⟨κ,one_div_pos.mpr hden,?_⟩
  intro Y R r _hr hcard hratio
  have hcard' : (Y.card:ℝ) ≤ C*E := by
    convert hcard using 1
    rw [mul_div_assoc, hratio,mul_pow]
    dsimp [C,E]
    ring
  have hh : (Y.card:ℝ) ≤ max C 1*E := hcard'.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le)
  change (Y.card:ℝ)*(1/(8*max C 1*E)) ≤ 1/8
  rw [mul_one_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hh]
theorem eventually_scaled_subdivision {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X] (qdim : ℕ) (CP A B H c₀ C LE d₀ ell : ℝ)
    (hpack : PolynomialPacking (X:=X) qdim CP) (hCP : 0 ≤ CP)
    (hA : 1 ≤ A) (hAB : A+3 ≤ B) (hH : 0 < H) (hc₀ : 2 ≤ c₀)
    (hC : 0 ≤ C) (hLE : 0 < LE) (hdc : d₀ ≤ 1/(9*LE)) (hell : 0 < ell)
    (M : ℕ → ℝ) (hMnon : ∀ j, 0 ≤ M j)
    (hM : ∀ lam : ℝ, 1 < lam → ∃ C : ℝ, 0 < C ∧ ∀ j, M j ≤ C*lam^j)
    (δ : ℕ → Type*) [∀ j, Fintype (δ j)] (ξ : ∀ j, δ j → X)
    (hξ : ∀ j i i', i ≠ i' → radius ell j ≤ dist (ξ j i) (ξ j i'))
    (ω : ∀ j, δ j → ℝ) (hω : ∀ j, MacroscopicAdmissible (ξ j) (radius ell j) d₀ (ω j))
    (hωmass : ∀ j, (∑ i, (ω j i)^2) ≤ M j)
    (h : X → ℕ → X ≃ₜ X)
    (hexp : ∀ x k, Expansion (h x k) x (radius ell k) C LE) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ radius ell (160*(qdim+1)*n) < 1/4 ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ (x : X) (k : ℕ) (Y : Finset X)
        (Ω : Set X) (f : X → ℝ) (K : ℝ → Set X) (a b : ℝ),
      let R := radius ell k
      let r := radius ell (k+160*(qdim+1)*n)
      a < b → (B+1)*R ≤ 1 → max H 1*R ≤ 1 → 3*R ≤ 1 →
      (∀ y ∈ Y, (A-1)*R ≤ dist y x ∧ dist y x ≤ (B+1)*R) →
      (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → r ≤ dist y z) →
      (∀ v, (A-1)*R ≤ dist v x → dist v x ≤ (B+1)*R → ∃ y ∈ Y, dist v y ≤ r) →
      (∀ v, dist v x ≤ (B+2)*R → v ∈ Ω) → ContinuousOn f Ω →
      (∀ v ∈ Ioo a b, IsPreconnected (K v)) →
      (∀ v ∈ Ioo a b, ∃ y ∈ K v, dist y x ≤ A*R) →
      (∀ v ∈ Ioo a b, 2*B*R < diam (K v)) →
      (∀ v ∈ Ioo a b, ∀ y ∈ K v, y ∈ Ω → f y=v) →
      LiteralTransitions f Y c₀ r a b κ H (Real.exp (-ell*n))
        (Real.exp (8*(qdim+1)*ell*n)) (Real.exp (-((80*(qdim+1):ℝ)*ell*n))) := by
  have hB : 0 ≤ B := by linarith only [hA,hAB]
  have hc : 0 < 1/(9*LE) := by positivity
  have hs := uniform_literal_subdivision qdim CP A B H c₀ C (1/(9*LE)) d₀ ell
    hpack hCP hA hAB hH hc₀ hC hc hdc hell M hMnon hM
  have hsc := eventually_flow_scales qdim ell c₀ H (max (C+2) (max (1/(9*LE)) 1)) hell
  filter_upwards [hs,hsc] with n hn hscale
  obtain ⟨κ,hκ,hκcount⟩ := candidate_slack (X:=X) qdim CP B ell hCP hB (160*(qdim+1)*n)
  refine ⟨hscale.1,hscale.2.1,κ,hκ,?_⟩
  intro x k Y Ω f K a b
  dsimp only
  let R := radius ell k
  let r := radius ell (k+160*(qdim+1)*n)
  let s := radius ell (k+2*n)
  have hR : 0 < R := radius_pos _ _
  have hr : 0 < r := radius_pos _ _
  have hsp : 0 < s := radius_pos _ _
  intro hab hRone hCone hthree hY hYsep hYnet hΩ hf hK hinner hdiam hlevel
  have hd : 2 ≤ 160*(qdim+1) := by omega
  have hdr : 2*n ≤ 160*(qdim+1)*n := Nat.mul_le_mul_right n hd
  have hrs : r ≤ s := radius_antitone hell.le (Nat.add_le_add_left hdr k)
  have hsR : s ≤ R := radius_antitone hell.le (Nat.le_add_right k (2*n))
  have hrR : r ≤ R := hrs.trans hsR
  have hSR : s ≤ R/4 := by
    dsimp [s,R]
    rw [radius_add]
    nlinarith only [mul_le_mul_of_nonneg_right hscale.2.2.2.2.1 hR.le]
  have hcR : c₀*r ≤ R := by
    dsimp [r,R]
    rw [radius_add]
    nlinarith only [mul_le_mul_of_nonneg_right hscale.2.2.1 hR.le]
  have hHR : 2*((H+3)*r) ≤ R := by
    dsimp [r,R]
    rw [radius_add]
    nlinarith only [mul_le_mul_of_nonneg_right hscale.2.2.2.1 hR.le]
  have hratioS : R/s=Real.exp (2*ell*n) := by
    dsimp [R,s]
    rw [radius_ratio]
    congr 1
    push_cast
    ring
  have hratioR : R/r=Real.exp ((160*(qdim+1):ℝ)*ell*n) := by
    dsimp [R,r]
    rw [radius_ratio]
    congr 1
    push_cast
    ring
  have hrr : r/s=radius ell ((160*(qdim+1)-2)*n) := by
    dsimp [r,s]
    rw [radius_sub_ratio ell k _ _ hdr, Nat.sub_mul]
  have hκY : (Fintype.card Y:ℝ)*κ ≤ 1/8 := by
    rw [Fintype.card_coe]
    apply hκcount Y R r hr
    · exact hpack x ((B+1)*R) r hr (hrR.trans (by nlinarith only [hB,hR])) hRone Y
        (fun y hy => by simpa only [dist_comm] using (hY y hy).2) hYsep
    · dsimp [R,r]
      exact radius_ratio _ _ _
  obtain ⟨T,hT,hTsep,hTnet⟩ := annular_net x A B R s hsp
  have htrans : max (C+2) (max (1/(9*LE)) 1)*(r/s) ≤ 1 := by
    rw [hrr]
    exact hscale.2.2.2.2.2
  have hmap (z : T) (v v' : X) (hv : dist v (z:X) ≤ 3*s) (hv' : dist v' (z:X) ≤ 3*s) :
      dist (h z (k+2*n) v) (h z (k+2*n) v') ≤ C/s*dist v v' ∧
      (1/(9*LE))/s*dist v v' ≤ dist (h z (k+2*n) v) (h z (k+2*n) v') := by
    have hh := expansion_ball_bounds (h z (k+2*n)) z s C LE 3 hsp hLE (by norm_num)
      (hexp z (k+2*n)) v v' hv hv'
    simpa only [show (3 : ℝ)^2 = 9 by norm_num, mul_comm LE 9] using hh
  have htarget : ∀ i j, i ≠ j → r/s ≤ dist (ξ ((160*(qdim+1)-2)*n) i) (ξ ((160*(qdim+1)-2)*n) j) := by
    rw [hrr]
    exact hξ _
  have hweight : MacroscopicAdmissible (ξ ((160*(qdim+1)-2)*n)) (r/s) d₀
      (ω ((160*(qdim+1)-2)*n)) := by rw [hrr]; exact hω _
  exact hn (fun y : Y => (y:X)) (fun z : T => (z:X)) (ξ ((160*(qdim+1)-2)*n))
    (fun z : T => h z (k+2*n)) x Ω f K a b κ R r s hab hκ hκY hR hr hsp hrs hSR hcR hHR
    hRone ((mul_le_mul_of_nonneg_left hrR (le_max_right H 1 |>.trans' zero_le_one)).trans hCone)
    ((mul_le_mul_of_nonneg_left hsR (by norm_num : (0:ℝ) ≤ 3)).trans hthree) htrans hratioS hratioR
    (fun y => (hY y y.property).2)
    (fun y z hyz => hYsep y y.property z z.property (fun he => hyz (Subtype.ext he)))
    (fun y z hyz => hTsep y y.property z z.property (fun he => hyz (Subtype.ext he)))
    htarget (fun z => by simpa only [dist_comm] using (hT z z.property).2)
    (fun v hl hu => by obtain ⟨y,hy,hd⟩ := hYnet v hl hu; exact ⟨⟨y,hy⟩,by simpa only [dist_comm] using hd⟩)
    (fun v hl hu => by obtain ⟨z,hz,hd⟩ := hTnet v hl hu; exact ⟨⟨z,hz⟩,hd⟩)
    hΩ hf hK hinner hdiam hlevel hmap (ω ((160*(qdim+1)-2)*n)) hweight (hωmass _)
end CannonNode
end
section
section
open Set Filter Finset
namespace CannonFlow
public structure FiniteFlow where
  size : ℕ → ℕ
  parent : (n : ℕ) → Fin (size (n+1)) → Fin (size n)
  weight : (n : ℕ) → Fin (size n) → ℝ
  nonneg : ∀ n v, 0 ≤ weight n v
  root_mass : ∑ v, weight 0 v = 1
  conserves : ∀ n v, weight n v = ∑ w, if parent n w = v then weight (n+1) w else 0
  good : (n : ℕ) → Fin (size n) → Prop
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
lemma conserve_expectation (n : ℕ) (f : Fin (T.size n) → ℝ) :
    ∑ v, T.weight n v * f v = ∑ w, T.weight (n+1) w * f (T.parent n w) := by
  classical
  simp_rw [T.conserves n, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  simp only [ite_mul, zero_mul]
  simp
lemma total_mass (n : ℕ) : ∑ v, T.weight n v = 1 := by
  induction n with
  | zero => exact T.root_mass
  | succ n ih =>
    have h := T.conserve_expectation n (fun _ => 1)
    simpa only [mul_one] using h.symm.trans (by simpa only [mul_one] using ih)
public def badCount : (n : ℕ) → Fin (T.size n) → ℕ
  | 0, _ => 0
  | n+1, v => badCount n (T.parent n v) + if T.good n (T.parent n v) then 0 else 1
public def expectedBad (n : ℕ) : ℝ := ∑ v, T.weight n v * (T.badCount n v : ℝ)
public def badMass (n : ℕ) : ℝ := ∑ v, T.weight n v * if T.good n v then 0 else 1
public def goodMass (n : ℕ) : ℝ := ∑ v, T.weight n v * if T.good n v then 1 else 0
lemma badMass_nonneg (n : ℕ) : 0 ≤ T.badMass n := by
  classical
  apply sum_nonneg
  intro v hv
  exact mul_nonneg (T.nonneg n v) (by split_ifs <;> norm_num)
lemma good_add_bad (n : ℕ) : T.goodMass n + T.badMass n = 1 := by
  classical
  unfold goodMass badMass
  rw [← sum_add_distrib]
  convert T.total_mass n using 1
  apply sum_congr rfl
  intro v hv
  split_ifs <;> ring
lemma expectedBad_succ (n : ℕ) : T.expectedBad (n+1) = T.expectedBad n + T.badMass n := by
  classical
  unfold expectedBad badMass
  simp only [badCount, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, mul_add, sum_add_distrib]
  exact congrArg₂ (· + ·)
    (T.conserve_expectation n (fun v => (T.badCount n v : ℝ))).symm
    (T.conserve_expectation n (fun v => if T.good n v then 0 else 1)).symm
lemma expectedBad_eq_sum (n : ℕ) : T.expectedBad n = ∑ k ∈ range n, T.badMass k := by
  induction n with
  | zero => simp [expectedBad, badCount]
  | succ n ih => rw [T.expectedBad_succ, ih, sum_range_succ]
lemma expectedBad_bound {c E : ℝ} (_hc : 0 < c)
    (henergy : ∀ n, ∑ v, T.weight n v *
      Real.exp (c * ((11 / 20 : ℝ) * T.badCount n v - (1 / 20 : ℝ) * n)) ≤ E)
    (n : ℕ) : c * ((11 / 20 : ℝ) * T.expectedBad n - (1 / 20 : ℝ) * n) + 1 ≤ E := by
  have htan : ∑ v, T.weight n v *
      (c * ((11 / 20 : ℝ) * T.badCount n v - (1 / 20 : ℝ) * n) + 1) ≤ E := by
    apply le_trans _ (henergy n)
    apply sum_le_sum
    intro v hv
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (T.nonneg n v)
  have heq : (∑ v, T.weight n v *
      (c * ((11 / 20 : ℝ) * T.badCount n v - (1 / 20 : ℝ) * n) + 1)) =
      c * ((11 / 20 : ℝ) * T.expectedBad n - (1 / 20 : ℝ) * n) + 1 := by
    calc
      _ = ∑ v, ((c * (11 / 20 : ℝ)) * (T.weight n v * T.badCount n v) +
            (1 - c * (1 / 20 : ℝ) * n) * T.weight n v) := by
        apply sum_congr rfl
        intro v hv
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, T.total_mass]; unfold expectedBad; ring
  rwa [heq] at htan
theorem arbitrarily_late_good_levels {c E : ℝ} (hc : 0 < c)
    (henergy : ∀ n, ∑ v, T.weight n v *
      Real.exp (c * ((11 / 20 : ℝ) * T.badCount n v - (1 / 20 : ℝ) * n)) ≤ E) :
    ∀ N : ℕ, ∃ n ≥ N, (1 / 2 : ℝ) ≤ T.goodMass n := by
  classical
  intro N
  by_contra hn
  have hbad : ∀ n, N ≤ n → (1 / 2 : ℝ) ≤ T.badMass n := by
    intro n hnN
    have hg : T.goodMass n < 1 / 2 := lt_of_not_ge (fun h => hn ⟨n,hnN,h⟩)
    linarith [T.good_add_bad n]
  have hlarge : ∃ n : ℕ, N ≤ n ∧ E + c * (11 / 40 : ℝ) * N < c * (9 / 40 : ℝ) * n + 1 := by
    obtain ⟨m,hm⟩ := exists_nat_gt ((E + c * (11 / 40 : ℝ) * N) / (c * (9 / 40 : ℝ)))
    refine ⟨max m N,le_max_right _ _,?_⟩
    have hd : 0 < c * (9 / 40 : ℝ) := by positivity
    have hh : E + c * (11 / 40 : ℝ) * N < c * (9 / 40 : ℝ) * m := by simpa [mul_comm] using (div_lt_iff₀ hd).mp hm
    have hmn : (m : ℝ) ≤ max m N := by exact_mod_cast le_max_left m N
    nlinarith
  obtain ⟨n,hnN,hnE⟩ := hlarge
  have hsum : ((n - N : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ T.expectedBad n := by
    rw [T.expectedBad_eq_sum]
    have he := sum_le_sum (s := Ico N n) (fun k hk => hbad k (mem_Ico.mp hk).1)
    have hs : ∑ k ∈ Ico N n, T.badMass k ≤ ∑ k ∈ range n, T.badMass k :=
      sum_le_sum_of_subset_of_nonneg (by intro k hk; exact mem_range.mpr (mem_Ico.mp hk).2)
        (fun k _ _ => T.badMass_nonneg k)
    simpa using he.trans hs
  rw [Nat.cast_sub hnN] at hsum
  have hb := T.expectedBad_bound hc henergy n
  nlinarith
end FiniteFlow
lemma probabilities_of_capacity {ι : Type*} [Fintype ι] (cap : ι → ℝ)
    (hcap : ∀ i, 0 ≤ cap i) (hmass : 1 ≤ ∑ i, cap i) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ∀ i, p i ≤ cap i := by
  let S := ∑ i, cap i
  have hS : 0 < S := lt_of_lt_of_le (by norm_num) hmass
  refine ⟨fun i => cap i / S, fun i => div_nonneg (hcap i) hS.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hS.ne'
  · intro i
    exact (div_le_iff₀ hS).mpr (by nlinarith [hcap i])
lemma probabilities_of_mixed_capacity {ι : Type*} [Fintype ι]
    (t : ι → ℝ) {L Q : ℝ} (ht : ∀ i, 0 ≤ t i) (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (hc : 1 ≤ ∑ i, min (L * t i) (Q * (t i)^2)) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, p i ≤ L * t i) ∧ ∀ i, p i ≤ Q * (t i)^2 := by
  obtain ⟨p,hp,hsum,hbound⟩ := probabilities_of_capacity
    (fun i => min (L*t i) (Q*(t i)^2))
    (fun i => le_min (mul_nonneg hL (ht i)) (mul_nonneg hQ (sq_nonneg _))) hc
  exact ⟨p,hp,hsum,fun i => (hbound i).trans (min_le_left _ _),
    fun i => (hbound i).trans (min_le_right _ _)⟩
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
lemma weight_le_one (n : ℕ) (v : Fin (T.size n)) : T.weight n v ≤ 1 := by
  rw [← T.total_mass n]
  exact Finset.single_le_sum (fun w _ => T.nonneg n w) (Finset.mem_univ v)
lemma linear_transition_product
    (p : (n : ℕ) → Fin (T.size (n+1)) → ℝ)
    (Δ : (n : ℕ) → Fin (T.size n) → ℝ) {Δ₀ α : ℝ}
    (hΔ₀ : 0 ≤ Δ₀) (hα : 0 ≤ α) (hroot : ∀ v, Δ 0 v = Δ₀)
    (hp : ∀ n v, 0 ≤ p n v)
    (hstep : ∀ n v, T.weight (n+1) v = p n v * T.weight n (T.parent n v))
    (hlin : ∀ n v, p n v * Δ n (T.parent n v) ≤ α * Δ (n+1) v) :
    ∀ n v, Δ₀ * T.weight n v ≤ α^n * Δ n v := by
  intro n
  induction n with
  | zero =>
    intro v
    simpa [hroot] using mul_le_mul_of_nonneg_left (T.weight_le_one 0 v) hΔ₀
  | succ n ih =>
    intro v
    calc
      Δ₀ * T.weight (n+1) v = p n v * (Δ₀ * T.weight n (T.parent n v)) := by
        rw [hstep]; ring
      _ ≤ p n v * (α^n * Δ n (T.parent n v)) :=
        mul_le_mul_of_nonneg_left (ih _) (hp n v)
      _ = α^n * (p n v * Δ n (T.parent n v)) := by ring
      _ ≤ α^n * (α * Δ (n+1) v) :=
        mul_le_mul_of_nonneg_left (hlin n v) (pow_nonneg hα n)
      _ = _ := by rw [pow_succ]; ring
lemma badCount_exp_succ (c : ℝ) (n : ℕ) (v : Fin (T.size (n+1))) :
    Real.exp (c * ((11/20:ℝ) * T.badCount (n+1) v - (1/20:ℝ) * (n+1))) =
      Real.exp (c * ((11/20:ℝ) * T.badCount n (T.parent n v) - (1/20:ℝ)*n)) *
      Real.exp (c * (if T.good n (T.parent n v) then -(1/20:ℝ) else 1/2)) := by
  rw [← Real.exp_add]
  congr 1
  simp only [badCount, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  split_ifs <;> ring
lemma quadratic_transition_product
    (p : (n : ℕ) → Fin (T.size (n+1)) → ℝ)
    (Δ : (n : ℕ) → Fin (T.size n) → ℝ) {Δ₀ c : ℝ}
    (hroot : ∀ v, Δ 0 v = Δ₀) (hp : ∀ n v, 0 ≤ p n v)
    (hstep : ∀ n v, T.weight (n+1) v = p n v * T.weight n (T.parent n v))
    (hq : ∀ n v, p n v *
      Real.exp (c * (if T.good n (T.parent n v) then -(1/20:ℝ) else 1/2)) *
      (Δ n (T.parent n v))^2 ≤ (Δ (n+1) v)^2) :
    ∀ n v, Δ₀^2 * T.weight n v *
      Real.exp (c * ((11/20:ℝ) * T.badCount n v - (1/20:ℝ) * n)) ≤ (Δ n v)^2 := by
  intro n
  induction n with
  | zero =>
    intro v
    simpa [badCount,hroot] using
      mul_le_mul_of_nonneg_left (T.weight_le_one 0 v) (sq_nonneg Δ₀)
  | succ n ih =>
    intro v
    rw [hstep, Nat.cast_add, Nat.cast_one, T.badCount_exp_succ]
    calc
      _ = (p n v * Real.exp (c * (if T.good n (T.parent n v) then -(1/20:ℝ) else 1/2))) *
        (Δ₀^2 * T.weight n (T.parent n v) *
          Real.exp (c * ((11/20:ℝ) * T.badCount n (T.parent n v) - (1/20:ℝ) * n))) := by ring
      _ ≤ (p n v * Real.exp (c * (if T.good n (T.parent n v) then -(1/20:ℝ) else 1/2))) *
          (Δ n (T.parent n v))^2 :=
        mul_le_mul_of_nonneg_left (ih _) (mul_nonneg (hp n v) (Real.exp_pos _).le)
      _ ≤ _ := hq n v
theorem good_levels_of_transitions
    (p : (n : ℕ) → Fin (T.size (n+1)) → ℝ)
    (Δ : (n : ℕ) → Fin (T.size n) → ℝ) {Δ₀ c E : ℝ}
    (hΔ₀ : 0 < Δ₀) (hc : 0 < c)
    (hroot : ∀ v, Δ 0 v = Δ₀) (hp : ∀ n v, 0 ≤ p n v)
    (hstep : ∀ n v, T.weight (n+1) v = p n v * T.weight n (T.parent n v))
    (hq : ∀ n v, p n v *
      Real.exp (c * (if T.good n (T.parent n v) then -(1/20:ℝ) else 1/2)) *
      (Δ n (T.parent n v))^2 ≤ (Δ (n+1) v)^2)
    (henergy : ∀ n, ∑ v, (Δ n v)^2 ≤ E) :
    ∀ N : ℕ, ∃ n ≥ N, (1/2:ℝ) ≤ T.goodMass n := by
  apply T.arbitrarily_late_good_levels hc (E := E / Δ₀^2)
  intro n
  apply (le_div_iff₀ (sq_pos_of_pos hΔ₀)).mpr
  have h := (Finset.sum_le_sum fun v _ =>
    T.quadratic_transition_product p Δ hroot hp hstep hq n v).trans (henergy n)
  convert h using 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  ring
end FiniteFlow
end CannonFlow
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.Subdivision ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
section
section
open Set Filter Finset
namespace CannonFlow
open Finset
open scoped Classical
public structure Subdivision (X : Type*) where
  degree : X → ℕ
  child : (x : X) → Fin (degree x) → X
  prob : (x : X) → Fin (degree x) → ℝ
  prob_pos : ∀ x i, 0 < prob x i
  prob_sum : ∀ x, ∑ i, prob x i = 1
public structure Population (X : Type*) where
  size : ℕ
  state : Fin size → X
namespace Subdivision
variable {X : Type*} (R : Subdivision X)
public def Offspring (P : Population X) := Σ v : Fin P.size, Fin (R.degree (P.state v))
public instance (P : Population X) : Fintype (R.Offspring P) := inferInstanceAs (Fintype (Σ v : Fin P.size, Fin (R.degree (P.state v))))
public def next (P : Population X) : Population X where
  size := Fintype.card (R.Offspring P)
  state i := R.child (P.state ((Fintype.equivFin (R.Offspring P)).symm i).1)
    ((Fintype.equivFin (R.Offspring P)).symm i).2
public def parentOf (P : Population X) : Fin (R.next P).size → Fin P.size :=
  fun i => ((Fintype.equivFin (R.Offspring P)).symm i).1
public def probOf (P : Population X) : Fin (R.next P).size → ℝ := fun i =>
  R.prob (P.state ((Fintype.equivFin (R.Offspring P)).symm i).1)
    ((Fintype.equivFin (R.Offspring P)).symm i).2
lemma fiber_sum (P : Population X) (w : Fin P.size → ℝ) (v : Fin P.size) :
    ∑ i, (if R.parentOf P i = v then R.probOf P i*w (R.parentOf P i) else 0) = w v := by
  classical
  let e := Fintype.equivFin (R.Offspring P)
  have heq : ∑ i, (if R.parentOf P i = v then R.probOf P i*w (R.parentOf P i) else 0) =
      ∑ p : R.Offspring P, if p.1=v then R.prob (P.state p.1) p.2*w p.1 else 0 := by
    apply Fintype.sum_equiv e.symm
    intro i
    rfl
  rw [heq]
  change (∑ p : (Σ u : Fin P.size, Fin (R.degree (P.state u))),
    if p.1=v then R.prob (P.state p.1) p.2*w p.1 else 0) = w v
  rw [Fintype.sum_sigma]
  simp_rw [sum_ite_irrel,← sum_mul,R.prob_sum,one_mul,sum_const_zero]
  simp
public def generation (x : X) : ℕ → Population X
  | 0 => ⟨1,fun _ => x⟩
  | n+1 => R.next (generation x n)
public def weights (x : X) : (n : ℕ) → Fin (R.generation x n).size → ℝ
  | 0, _ => 1
  | n+1, i => R.probOf (R.generation x n) i *
      weights x n (R.parentOf (R.generation x n) i)
lemma weights_pos (x : X) : ∀ n i, 0 < R.weights x n i := by
  intro n
  induction n with
  | zero => intro i; exact zero_lt_one
  | succ n ih =>
    intro i
    exact mul_pos (R.prob_pos _ _) (ih _)
public def flow (x : X) (good : X → Prop) : FiniteFlow where
  size n := (R.generation x n).size
  parent n := R.parentOf (R.generation x n)
  weight := R.weights x
  nonneg n i := (R.weights_pos x n i).le
  root_mass := by
    change (∑ _ : Fin 1, (1:ℝ)) = 1
    simp
  conserves n v := (R.fiber_sum (R.generation x n) (R.weights x n) v).symm
  good n v := good ((R.generation x n).state v)
theorem flow_step (x : X) (good : X → Prop) (n : ℕ)
    (i : Fin ((R.flow x good).size (n+1))) :
    (R.flow x good).weight (n+1) i = R.probOf (R.generation x n) i *
      (R.flow x good).weight n ((R.flow x good).parent n i) := rfl
end Subdivision
namespace FiniteFlow
variable (T : FiniteFlow)
public def ancestor (n : ℕ) : (m : ℕ) → Fin (T.size (n+m)) → Fin (T.size n)
  | 0, v => v
  | m+1, v => ancestor n m (T.parent (n+m) v)
theorem conditional_weight {α : ℝ} (hα : 0 ≤ α)
    (hstep : ∀ n v, T.weight (n+1) v ≤ α*T.weight n (T.parent n v)) :
    ∀ n m v, T.weight (n+m) v ≤ α^m*T.weight n (T.ancestor n m v) := by
  intro n m
  induction m with
  | zero => intro v; simp [ancestor]
  | succ m ih =>
    intro v
    calc
      _ ≤ α*T.weight (n+m) (T.parent (n+m) v) := hstep _ _
      _ ≤ α*(α^m*T.weight n (T.ancestor n m (T.parent (n+m) v))) :=
        mul_le_mul_of_nonneg_left (ih _) hα
      _ = _ := by simp only [ancestor,pow_succ]; ring
theorem ancestor_conserves (n m : ℕ) (v : Fin (T.size n)) :
    ∑ w, (if T.ancestor n m w = v then T.weight (n+m) w else 0) = T.weight n v := by
  classical
  induction m with
  | zero =>
    change (∑ w : Fin (T.size n), if w=v then T.weight n w else 0) = T.weight n v
    simp
  | succ m ih =>
    calc
      _ = ∑ w, T.weight (n+m+1) w *
          (if T.ancestor n m (T.parent (n+m) w) = v then 1 else 0) := by
        apply sum_congr rfl
        intro w _
        simp only [ancestor,mul_ite,mul_one,mul_zero]
        rfl
      _ = ∑ u, T.weight (n+m) u * (if T.ancestor n m u = v then 1 else 0) :=
        (T.conserve_expectation (n+m) (fun u => if T.ancestor n m u = v then 1 else 0)).symm
      _ = _ := by simpa only [mul_ite,mul_one,mul_zero] using ih
end FiniteFlow
end CannonFlow
namespace CannonFlow.FiniteFlow
open Finset
variable (T : CannonFlow.FiniteFlow)
theorem descendant_displacement {X : Type*} [MetricSpace X]
    (center : (n : ℕ) → Fin (T.size n) → X) (r : ℕ → ℝ)
    (B C θ : ℝ) (hr : ∀ n, 0 ≤ r n) (hBC : B ≤ C*(1-θ))
    (hscale : ∀ n, r (n+1) = θ*r n)
    (hstep : ∀ n v, dist (center (n+1) v) (center n (T.parent n v)) ≤ B*r n) :
    ∀ n m v, dist (center (n+m) v) (center n (T.ancestor n m v)) ≤
      C*(r n-r (n+m)) := by
  intro n m
  induction m with
  | zero => intro v; simp [ancestor]
  | succ m ih =>
    intro v
    have hed : B*r (n+m) ≤ C*(r (n+m)-r (n+m+1)) := by
      have hh := mul_le_mul_of_nonneg_right hBC (hr (n+m))
      rw [hscale]
      nlinarith only [hh]
    calc
      _ ≤ dist (center (n+m+1) v) (center (n+m) (T.parent (n+m) v)) +
          dist (center (n+m) (T.parent (n+m) v))
            (center n (T.ancestor n m (T.parent (n+m) v))) := dist_triangle _ _ _
      _ ≤ B*r (n+m) + C*(r n-r (n+m)) := add_le_add (hstep _ _) (ih _)
      _ ≤ C*(r (n+m)-r (n+m+1)) + C*(r n-r (n+m)) := add_le_add hed le_rfl
      _ = _ := by ring_nf
theorem centers_separated {X : Type*} [MetricSpace X]
    (center : (n : ℕ) → Fin (T.size n) → X) (r : ℕ → ℝ)
    (B H θ : ℝ) (hr : ∀ n, 0 ≤ r n)
    (hscale : ∀ n, r (n+1) = θ*r n) (hbudget : H*θ ≤ H-2*B)
    (hroot : ∀ i j, i ≠ j → H*r 0 ≤ dist (center 0 i) (center 0 j))
    (hstep : ∀ n v, dist (center (n+1) v) (center n (T.parent n v)) ≤ B*r n)
    (hsibling : ∀ n i j, T.parent n i = T.parent n j → i ≠ j →
      H*r (n+1) ≤ dist (center (n+1) i) (center (n+1) j)) :
    ∀ n i j, i ≠ j → H*r n ≤ dist (center n i) (center n j) := by
  intro n
  induction n with
  | zero => exact hroot
  | succ n ih =>
    intro i j hij
    by_cases hp : T.parent n i = T.parent n j
    · exact hsibling n i j hp hij
    · have hpar := ih _ _ hp
      have hii := hstep n i
      have hjj := hstep n j
      have ht₁ := dist_triangle (center n (T.parent n i)) (center (n+1) i)
        (center n (T.parent n j))
      have ht₂ := dist_triangle (center (n+1) i) (center (n+1) j)
        (center n (T.parent n j))
      rw [dist_comm (center n (T.parent n i)) (center (n+1) i)] at ht₁
      have hb := mul_le_mul_of_nonneg_right hbudget (hr n)
      rw [hscale]
      nlinarith only [hpar,hii,hjj,ht₁,ht₂,hb]
end CannonFlow.FiniteFlow
end
namespace CannonNode
open Set Metric Finset CannonFlow
open scoped Classical
theorem source_rule_of_subdivisions {X : Type*} [MetricSpace X]
    (f : X → ℝ) (x₀ : X) (ε ell c₀ B H L Qg Qb : ℝ) (kmin D : ℕ)
    (hB : 0 ≤ B) (hθ : radius ell D ≤ 1/2)
    (Y : SourceNode f x₀ ε ell c₀ B kmin → Finset X)
    (good : SourceNode f x₀ ε ell c₀ B kmin → Prop)
    (hY : ∀ v, ∀ y ∈ Y v, dist y v.center ≤ B*radius ell v.depth)
    (htrans : ∀ v,
      ∃ S : Finset (Y v),
        (∀ y ∈ S, 0 < fraction v.a v.b
          (lower f y (c₀*radius ell (v.depth+D))) (upper f y (c₀*radius ell (v.depth+D)))) ∧
        (∀ y ∈ S, ∀ z ∈ S, y ≠ z →
          H*radius ell (v.depth+D) < dist (y:X) z) ∧
        ∃ p : S → ℝ, (∀ y, 0 < p y) ∧ (∑ y, p y = 1) ∧
        (∀ y, p y ≤ L*fraction v.a v.b
          (lower f (y.val:X) (c₀*radius ell (v.depth+D)))
          (upper f (y.val:X) (c₀*radius ell (v.depth+D)))) ∧
        ∀ y, p y ≤ (if good v then Qg else Qb)*
          (fraction v.a v.b (lower f (y.val:X) (c₀*radius ell (v.depth+D)))
            (upper f (y.val:X) (c₀*radius ell (v.depth+D))))^2) :
    ∃ R : Subdivision (SourceNode f x₀ ε ell c₀ B kmin),
      (∀ v i, (R.child v i).depth=v.depth+D) ∧
      (∀ v i, dist (R.child v i).center v.center ≤ B*radius ell v.depth) ∧
      (∀ v i j, i ≠ j → H*radius ell (v.depth+D) <
        dist (R.child v i).center (R.child v j).center) ∧
      (∀ v i, R.prob v i*v.length ≤ L*(R.child v i).length) ∧
      (∀ v i, R.prob v i*v.length^2 ≤
        (if good v then Qg else Qb)*(R.child v i).length^2) ∧
      ∀ v i, (R.child v i).length ≤ v.length := by
  classical
  choose S hpos hsep p hp hsum hl hq using htrans
  let e := fun v => (Fintype.equivFin (S v)).symm
  let child := fun (v : SourceNode f x₀ ε ell c₀ B kmin) (i : Fin (Fintype.card (S v))) => v.child D ((e v i).val:X) hB hθ
    (hY v (e v i).val (e v i).val.property) (hpos v (e v i).val (e v i).property)
  let R : Subdivision (SourceNode f x₀ ε ell c₀ B kmin) := {
    degree := fun v => Fintype.card (S v)
    child := child
    prob := fun v i => p v (e v i)
    prob_pos := fun v i => hp v (e v i)
    prob_sum := fun v => by
      exact (Fintype.sum_equiv (e v) (fun i => p v (e v i)) (p v) (fun _ => rfl)).trans (hsum v) }
  have hlength (v) (i : Fin (R.degree v)) :
      (R.child v i).length = v.length * fraction v.a v.b
        (lower f ((e v i).val:X) (c₀*radius ell (v.depth+D)))
        (upper f ((e v i).val:X) (c₀*radius ell (v.depth+D))) := by
    exact SourceNode.child_length v D ((e v i).val:X) hB hθ
      (hY v (e v i).val (e v i).val.property) (hpos v (e v i).val (e v i).property)
  refine ⟨R,fun _ _ => rfl,fun v i => hY v (e v i).val (e v i).val.property,?_,?_,?_,?_⟩
  · intro v i j hij
    apply hsep v (e v i).val (e v i).property (e v j).val (e v j).property
    intro he
    exact hij ((e v).injective (Subtype.ext he))
  · intro v i
    change p v (e v i)*v.length ≤ L*(R.child v i).length
    have hh := mul_le_mul_of_nonneg_right (hl v (e v i)) v.length_pos.le
    calc
      _ ≤ _ := hh
      _ = _ := by rw [hlength]; ring
  · intro v i
    change p v (e v i)*v.length^2 ≤ (if good v then Qg else Qb)*(R.child v i).length^2
    have hh := mul_le_mul_of_nonneg_right (hq v (e v i)) (sq_nonneg v.length)
    calc
      _ ≤ _ := hh
      _ = _ := by rw [hlength]; ring
  · intro v i
    change min v.b _ - max v.a _ ≤ v.b-v.a
    exact sub_le_sub (min_le_left _ _) (le_max_left _ _)
end CannonNode
end
section
open Set Metric
namespace CannonNode
open Set Metric Filter Topology
theorem exists_nonlocally_constant {X : Type*} [MetricSpace X] (f : X → ℝ)
    (K : Set X) (hK : IsPreconnected K)
    (hvar : ∃ y ∈ K, ∃ z ∈ K, f y ≠ f z) :
    ∃ x ∈ K, ∀ r : ℝ, 0 < r → ∃ y ∈ ball x r, f y ≠ f x := by
  classical
  by_contra hn
  push Not at hn
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hc : IsLocallyConstant (fun x : K => f x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨r,hr,hconst⟩ := hn x x.property
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact hconst y (show (y:X) ∈ ball (x:X) r from hy)
  obtain ⟨y,hy,z,hz,hneq⟩ := hvar
  exact hneq (hc.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨z,hz⟩)
theorem root_at_scale {X : Type*} [MetricSpace X] [ProperSpace X]
    (f : X → ℝ) (x : X) (Ω : Set X) (c₀ R : ℝ)
    (hc₀ : 0 < c₀) (hR : 0 < R) (hf : ContinuousOn f Ω)
    (hloc : closedBall x (c₀*R) ⊆ Ω)
    (hunit : ∀ y ∈ Ω, f y ∈ Icc (0:ℝ) 1)
    (hvar : ∀ r : ℝ, 0 < r → ∃ y ∈ ball x r, f y ≠ f x) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      lower f x (c₀*R) < a ∧ b < upper f x (c₀*R) := by
  obtain ⟨y,hy,hneq⟩ := hvar (c₀*R) (mul_pos hc₀ hR)
  exact exists_node_interval f x (c₀*R) (mul_pos hc₀ hR).le (hf.mono hloc)
    (fun y hy => hunit y (hloc hy))
    ⟨y,ball_subset_closedBall hy,x,mem_closedBall_self (mul_pos hc₀ hR).le,hneq⟩
end CannonNode
end
namespace CannonNode
open Set Metric Finset Filter Topology CannonPacking CannonAnnular CannonMagnification CannonFlow
open scoped Classical
public structure SourceConstruction {X : Type*} [MetricSpace X] (f : X → ℝ) (x₀ : X)
    (ε ell c₀ A B H ρ : ℝ) (qdim n : ℕ) where
  kmin : ℕ
  small : ∀ k ≥ kmin, radius ell k ≤ ρ
  root : SourceNode f x₀ ε ell c₀ (B+1) kmin
  root_depth : root.depth=kmin
  pattern_small : c₀*radius ell (160*(qdim+1)*n) ≤ 1
  κ : ℝ
  κpos : 0 < κ
  Y : SourceNode f x₀ ε ell c₀ (B+1) kmin → Finset X
  Yloc : ∀ v, ∀ y ∈ Y v, (A-1)*radius ell v.depth ≤ dist y v.center ∧
    dist y v.center ≤ (B+1)*radius ell v.depth
  Ysep : ∀ v, ∀ y ∈ Y v, ∀ z ∈ Y v, y ≠ z →
    radius ell (v.depth+160*(qdim+1)*n) ≤ dist y z
  Ynet : ∀ v w, (A-1)*radius ell v.depth ≤ dist w v.center →
    dist w v.center ≤ (B+1)*radius ell v.depth →
    ∃ y ∈ Y v, dist w y ≤ radius ell (v.depth+160*(qdim+1)*n)
  rule : Subdivision (SourceNode f x₀ ε ell c₀ (B+1) kmin)
  child_depth : ∀ v i, (rule.child v i).depth=v.depth+160*(qdim+1)*n
  child_move : ∀ v i, dist (rule.child v i).center v.center ≤ (B+1)*radius ell v.depth
  child_sep : ∀ v i j, i ≠ j → H*radius ell (v.depth+160*(qdim+1)*n) <
    dist (rule.child v i).center (rule.child v j).center
  child_linear : ∀ v i, rule.prob v i*v.length ≤ Real.exp (-ell*n)*(rule.child v i).length
  child_quadratic : ∀ v i, rule.prob v i*v.length^2 ≤
    (if LiteralGood f (Y v) c₀ (radius ell (v.depth+160*(qdim+1)*n)) v.a v.b κ
      then Real.exp (8*(qdim+1)*ell*n) else Real.exp (-((80*(qdim+1):ℝ)*ell*n)))*
        (rule.child v i).length^2
  child_length_le : ∀ v i, (rule.child v i).length ≤ v.length
lemma exists_source_threshold (ell B H L c₀ ε d₁ ρ : ℝ)
    (hell : 0 < ell) (hε : 0 < ε) (hd₁ : 0 < d₁) (hρ : 0 < ρ) :
    ∃ kmin : ℕ, ∀ k ≥ kmin,
      radius ell k ≤ ρ ∧ (B+1)*radius ell k ≤ 1 ∧ max H 1*radius ell k ≤ 1 ∧
      3*radius ell k ≤ 1 ∧ 2*B*radius ell k < d₁ ∧
      (B+2)*radius ell k ≤ ε ∧ 2*(B+1)*radius ell k ≤ ε ∧
      L*c₀*radius ell k ≤ ε := by
  have ht := radius_tendsto hell
  have hc (C t : ℝ) (ht' : 0 < t) : ∀ᶠ k : ℕ in atTop, C*radius ell k < t := by
    have hh : Tendsto (fun k => C*radius ell k) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul C
    exact hh.eventually (gt_mem_nhds ht')
  apply eventually_atTop.mp
  filter_upwards [ht.eventually (gt_mem_nhds hρ),hc (B+1) 1 zero_lt_one,
    hc (max H 1) 1 zero_lt_one,hc 3 1 zero_lt_one,hc (2*B) d₁ hd₁,
    hc (B+2) ε hε,hc (2*(B+1)) ε hε,hc (L*c₀) ε hε] with k hk hB hH h3 hd hε₁ hε₂ hL
  exact ⟨hk.le,hB.le,hH.le,h3.le,hd,hε₁.le,hε₂.le,hL.le⟩
theorem exists_source_construction {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X] (qdim : ℕ) (CP A B H c₀ C LE d₀ ell L : ℝ)
    (hpack : PolynomialPacking (X:=X) qdim CP) (hCP : 0 ≤ CP)
    (hA : 1 ≤ A) (hAB : A+3 ≤ B) (hH : 0 < H) (hc₀ : 2 ≤ c₀)
    (hC : 0 ≤ C) (hLE : 0 < LE) (hdc : d₀ ≤ 1/(9*LE)) (hell : 0 < ell)
    (hL : 1 ≤ L) (hLc : L*c₀ ≤ A)
    (M : ℕ → ℝ) (hMnon : ∀ j, 0 ≤ M j)
    (hM : ∀ lam : ℝ, 1 < lam → ∃ C : ℝ, 0 < C ∧ ∀ j, M j ≤ C*lam^j)
    (δ : ℕ → Type*) [∀ j, Fintype (δ j)] (ξ : ∀ j, δ j → X)
    (hξ : ∀ j i i', i ≠ i' → radius ell j ≤ dist (ξ j i) (ξ j i'))
    (ω : ∀ j, δ j → ℝ) (hω : ∀ j, MacroscopicAdmissible (ξ j) (radius ell j) d₀ (ω j))
    (hωmass : ∀ j, (∑ i, (ω j i)^2) ≤ M j)
    (h : X → ℕ → X ≃ₜ X)
    (hexp : ∀ x k, Expansion (h x k) x (radius ell k) C LE)
    (hpaths : ∀ x u v : X, ∀ r : ℝ, 0 < r → dist u x ≤ r → dist v x ≤ r →
      JoinedIn (ball x (L*r)) u v)
    (Ω : Set X) (f : X → ℝ) (hf : ContinuousOn f Ω)
    (hunit : ∀ y ∈ Ω, f y ∈ Icc (0:ℝ) 1)
    (K : ℝ → Set X) (d₁ : ℝ) (hd₁ : 0 < d₁)
    (hK : ∀ t ∈ Ioo (0:ℝ) 1, IsPreconnected (K t) ∧ d₁ ≤ diam (K t) ∧
      ∀ y ∈ K t, y ∈ Ω → f y=t)
    (hhit : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u v, ∀ p : Path u v, Set.range p ⊆ Ω →
      f u < t → t < f v → (K t ∩ Set.range p).Nonempty)
    (x₀ : X) (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hloc : closedBall x₀ (2*ε) ⊆ Ω)
    (hvar : ∀ r : ℝ, 0 < r → ∃ y ∈ ball x₀ r, f y ≠ f x₀) :
    ∃ n : ℕ, 0 < n ∧ radius ell (160*(qdim+1)*n) < 1/4 ∧
      Nonempty (SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n) := by
  obtain ⟨n,hns,hsc⟩ := ((eventually_scaled_subdivision qdim CP A B H c₀ C LE d₀ ell
    hpack hCP hA hAB hH hc₀ hC hLE hdc hell M hMnon hM δ ξ hξ ω hω hωmass h hexp).and
      (eventually_flow_scales qdim ell c₀ H C hell)).exists
  obtain ⟨hn,hθ,κ,hκ,hnode⟩ := hns
  obtain ⟨kmin,hsmall⟩ := exists_source_threshold ell B H L c₀ ε d₁ ρ hell hε hd₁ hρ
  have hB : 0 ≤ B+1 := by linarith only [hA,hAB]
  have hc₀pos : 0 < c₀ := by linarith only [hc₀]
  let V := SourceNode f x₀ ε ell c₀ (B+1) kmin
  have hnodeΩ (v : V) (w : X) (hw : dist w v.center ≤ (B+2)*radius ell v.depth) : w ∈ Ω := by
    have hx := mem_closedBall.mp (v.center_mem hB)
    have ht := dist_triangle w v.center x₀
    have hs := (hsmall v.depth v.lowerDepth).2.2.2.2.2.1
    apply hloc
    rw [mem_closedBall]
    linarith only [hx,ht,hw,hs]
  have hlocal (v : V) : closedBall v.center (L*c₀*radius ell v.depth) ⊆ Ω := by
    intro w hw
    apply hnodeΩ v w
    have hmul := mul_le_mul_of_nonneg_right hLc (radius_pos ell v.depth).le
    have hm := mul_le_mul_of_nonneg_right (by linarith only [hAB] : A ≤ B+2)
      (radius_pos ell v.depth).le
    exact (mem_closedBall.mp hw).trans (hmul.trans hm)
  have hrootloc : closedBall x₀ (c₀*radius ell kmin) ⊆ Ω := by
    intro w hw
    apply hloc
    have hs := (hsmall kmin le_rfl).2.2.2.2.2.2.2
    have hmul := mul_le_mul_of_nonneg_right hL (mul_pos hc₀pos (radius_pos ell kmin)).le
    rw [mem_closedBall] at hw ⊢
    nlinarith only [hs,hmul,hw,hε]
  obtain ⟨a,b,ha,hab,hb,hla,hub⟩ := root_at_scale f x₀ Ω c₀ (radius ell kmin) hc₀pos
    (radius_pos ell kmin) hf hrootloc hunit hvar
  let root : V := ⟨x₀,kmin,le_rfl,a,b,ha,hab,hb,⟨hla.le,hub.le⟩,by
    simpa only [dist_self,zero_add] using (hsmall kmin le_rfl).2.2.2.2.2.2.1⟩
  choose Y hYloc hYsep hYnet using fun v : V => annular_net v.center A B (radius ell v.depth)
    (radius ell (v.depth+160*(qdim+1)*n)) (radius_pos _ _)
  let good := fun v : V => LiteralGood f (Y v) c₀ (radius ell (v.depth+160*(qdim+1)*n)) v.a v.b κ
  have htrans (v : V) : LiteralTransitions f (Y v) c₀ (radius ell (v.depth+160*(qdim+1)*n))
      v.a v.b κ H (Real.exp (-ell*n)) (Real.exp (8*(qdim+1)*ell*n))
        (Real.exp (-((80*(qdim+1):ℝ)*ell*n))) := by
    have hv (t : ℝ) (ht : t ∈ Ioo v.a v.b) : t ∈ Ioo (0:ℝ) 1 :=
      ⟨v.apos.trans ht.1,ht.2.trans v.bone⟩
    have hlevelhit := node_level_hits f Ω K v.center (radius ell v.depth) c₀ L v.a v.b
      (radius_pos _ _) hc₀pos hL hf (hlocal v) v.straddle
      (fun u w hu hw => by
        simpa only [mul_assoc] using hpaths v.center u w (c₀*radius ell v.depth)
          (mul_pos hc₀pos (radius_pos _ _)) (mem_closedBall.mp hu) (mem_closedBall.mp hw))
      (fun t ht => hhit t (hv t ht))
    have hk := hsmall v.depth v.lowerDepth
    exact hnode v.center v.depth (Y v) Ω f K v.a v.b v.ab hk.2.1 hk.2.2.1 hk.2.2.2.1
      (hYloc v) (hYsep v) (hYnet v) (hnodeΩ v) hf
      (fun t ht => (hK t (hv t ht)).1)
      (fun t ht => by
        obtain ⟨w,hw,hd⟩ := hlevelhit t ht
        exact ⟨w,hw,hd.trans (mul_le_mul_of_nonneg_right hLc (radius_pos _ _).le)⟩)
      (fun t ht => hk.2.2.2.2.1.trans_le (hK t (hv t ht)).2.1)
      (fun t ht => (hK t (hv t ht)).2.2)
  obtain ⟨R,hdepth,hmove,hsep,hlin,hquad,hlen⟩ := source_rule_of_subdivisions f x₀ ε ell c₀ (B+1) H
    (Real.exp (-ell*n)) (Real.exp (8*(qdim+1)*ell*n)) (Real.exp (-((80*(qdim+1):ℝ)*ell*n)))
    kmin (160*(qdim+1)*n) hB (hθ.le.trans (by norm_num)) Y good
    (fun v y hy => (hYloc v y hy).2) htrans
  exact ⟨n,hn,hθ,⟨{
    kmin := kmin, small := fun k hk => (hsmall k hk).1, root := root, root_depth := rfl, pattern_small := hsc.2.2.1,
    κ := κ, κpos := hκ, Y := Y, Yloc := hYloc, Ysep := hYsep, Ynet := hYnet,
    rule := R, child_depth := hdepth, child_move := hmove, child_sep := hsep,
    child_linear := hlin, child_quadratic := hquad, child_length_le := hlen }⟩⟩
end CannonNode
end
section
open Set Filter Finset
namespace CannonFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
namespace FiniteFlow
open scoped Classical
variable (T : FiniteFlow)
end FiniteFlow
end CannonFlow
namespace CannonFlow
open Finset
open scoped Classical
end CannonFlow
namespace CannonFlow.Subdivision
open Finset
variable {X : Type*} (R : Subdivision X) (x : X)
lemma generation_property (P : X → Prop) (hx : P x)
    (hc : ∀ y i, P y → P (R.child y i)) :
    ∀ n i, P ((R.generation x n).state i) := by
  intro n
  induction n with
  | zero => intro i; exact hx
  | succ n ih =>
    intro i
    let u := ((Fintype.equivFin (R.Offspring (R.generation x n))).symm i)
    exact hc _ u.2 (ih u.1)
lemma generation_depth (dep : X → ℕ) (D : ℕ)
    (hdep : ∀ y i, dep (R.child y i)=dep y+D) :
    ∀ n i, dep ((R.generation x n).state i)=dep x+D*n := by
  intro n
  induction n with
  | zero => intro i; simp [generation]
  | succ n ih =>
    intro i
    let u := ((Fintype.equivFin (R.Offspring (R.generation x n))).symm i)
    change dep (R.child ((R.generation x n).state u.1) u.2)=_
    rw [hdep,ih,Nat.mul_succ,Nat.add_assoc]
lemma generation_siblings {Z : Type*} [MetricSpace Z] (pos : X → Z)
    (sep : X → ℝ) (hs : ∀ y i j, i ≠ j → sep y ≤ dist (pos (R.child y i)) (pos (R.child y j)))
    (n : ℕ) (i j : Fin (R.generation x (n+1)).size)
    (hp : R.parentOf (R.generation x n) i=R.parentOf (R.generation x n) j) (hij : i ≠ j) :
    sep ((R.generation x n).state (R.parentOf (R.generation x n) i)) ≤
      dist (pos ((R.generation x (n+1)).state i)) (pos ((R.generation x (n+1)).state j)) := by
  let e := Fintype.equivFin (R.Offspring (R.generation x n))
  obtain ⟨⟨u,ui⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨v,vj⟩,rfl⟩ := e.surjective j
  have huv : u=v := by
    change (e.symm (e ⟨u,ui⟩)).1 = (e.symm (e ⟨v,vj⟩)).1 at hp
    erw [e.symm_apply_apply, e.symm_apply_apply] at hp
    exact hp
  subst v
  have hne : ui ≠ vj := by
    intro he
    subst vj
    exact hij rfl
  change sep ((R.generation x n).state (e.symm (e ⟨u,ui⟩)).1) ≤
    dist (pos (R.child ((R.generation x n).state (e.symm (e ⟨u,ui⟩)).1)
      (e.symm (e ⟨u,ui⟩)).2))
      (pos (R.child ((R.generation x n).state (e.symm (e ⟨u,vj⟩)).1)
      (e.symm (e ⟨u,vj⟩)).2))
  erw [e.symm_apply_apply, e.symm_apply_apply]
  exact hs _ ui vj hne
end CannonFlow.Subdivision
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.State ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
open Set Finset MeasureTheory Filter
namespace CannonPairCost
open scoped Classical
lemma sum_measure_le_multiplicity {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : Finset I) (B : I → Set X)
    (hm : ∀ i ∈ s, MeasurableSet (B i)) {M : ℝ}
    (hM : ∀ x, (s.filter (fun i => x ∈ B i)).card ≤ M) :
    ∑ i ∈ s, μ.real (B i) ≤ M * μ.real univ := by
  classical
  have hint : ∀ i ∈ s, Integrable ((B i).indicator (fun _ => (1 : ℝ))) μ := by
    intro i hi
    exact (integrable_const 1).indicator (hm i hi)
  have hid : ∀ x, (∑ i ∈ s, (B i).indicator (fun _ => (1 : ℝ)) x) ≤ M := by
    intro x
    simpa only [Set.indicator_apply, Finset.sum_boole] using hM x
  have h := integral_mono (integrable_finsetSum s hint) (integrable_const M) hid
  rw [integral_finsetSum s hint, integral_const] at h
  have heq : (∑ i ∈ s, ∫ x, (B i).indicator (fun _ => (1 : ℝ)) x ∂μ) =
      ∑ i ∈ s, μ.real (B i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator_const _ (hm i hi)]
    simp
  rw [heq] at h
  simpa only [smul_eq_mul, mul_comm] using h
theorem finite_pair_bound {X I P : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (pairs : Finset P)
    (pay : P → I) (B : P → Set X) (Δ weight : I → ℝ)
    (hm : ∀ p ∈ pairs, MeasurableSet (B p))
    {c A Pstar M : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hP : 0 ≤ Pstar)
    (hweight : ∀ p ∈ pairs, Pstar ≤ weight (pay p))
    (hgap : ∀ p ∈ pairs, A * weight (pay p) ≤ Δ (pay p))
    (hcost : ∀ p ∈ pairs, c * Δ (pay p)^2 ≤ μ.real (B p))
    (hmult : ∀ x, (pairs.filter (fun p => x ∈ B p)).card ≤ M) :
    (pairs.card : ℝ) * c * A^2 * Pstar^2 ≤ M * μ.real univ := by
  have hlocal : ∀ p ∈ pairs, c * A^2 * Pstar^2 ≤ μ.real (B p) := by
    intro p hp
    have h₁ := mul_le_mul_of_nonneg_left (hweight p hp) hA
    have h₂ := h₁.trans (hgap p hp)
    have h₃ : (A * Pstar)^2 ≤ Δ (pay p)^2 :=
      sq_le_sq₀ (mul_nonneg hA hP) (le_trans (mul_nonneg hA hP) h₂) |>.mpr h₂
    calc
      _ = c * (A * Pstar)^2 := by ring
      _ ≤ c * Δ (pay p)^2 := mul_le_mul_of_nonneg_left h₃ hc
      _ ≤ _ := hcost p hp
  calc
    _ = ∑ p ∈ pairs, c * A^2 * Pstar^2 := by simp; ring
    _ ≤ ∑ p ∈ pairs, μ.real (B p) := Finset.sum_le_sum hlocal
    _ ≤ _ := sum_measure_le_multiplicity μ pairs B hm hmult
lemma cost_comparison {N F c A Pstar M mass η k : ℝ}
    (hc : 0 ≤ c) (_hA : 0 ≤ A) (hP : 0 ≤ Pstar) (hη : 0 ≤ η)
    (hN : 0 ≤ N) (hk : 0 < k)
    (hfar : η * N^2 ≤ F) (hclass : 1 / k ≤ N * Pstar)
    (hbound : F * c * A^2 * Pstar^2 ≤ M * mass) :
    η * c * A^2 ≤ M * mass * k^2 := by
  have hh : (1 / k)^2 ≤ (N * Pstar)^2 :=
    (sq_le_sq₀ (by positivity) (mul_nonneg hN hP)).mpr hclass
  have hlow : η * c * A^2 * (1 / k)^2 ≤ F * c * A^2 * Pstar^2 := by
    calc
      _ ≤ η * c * A^2 * (N * Pstar)^2 :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (η * N^2) * c * A^2 * Pstar^2 := by ring
      _ ≤ _ := by gcongr
  have h := mul_le_mul_of_nonneg_right (hlow.trans hbound) (sq_nonneg k)
  field_simp at h
  nlinarith
theorem not_frequently_exp_le_quadratic {c : ℝ} (hc : 0 < c)
    (C k₀ D : ℝ) :
    ¬ ∃ᶠ n : ℕ in atTop,
      Real.exp (c * n) ≤ C * (k₀ + D * n)^2 := by
  have h₀ := (isLittleO_pow_exp_pos_mul_atTop 0 hc).const_mul_left (C * k₀^2)
  have h₁ := (isLittleO_pow_exp_pos_mul_atTop 1 hc).const_mul_left (2*C*k₀*D)
  have h₂ := (isLittleO_pow_exp_pos_mul_atTop 2 hc).const_mul_left (C*D^2)
  have hpoly : (fun x : ℝ => C * (k₀ + D * x)^2) =o[atTop]
      (fun x => Real.exp (c * x)) := by
    have hsum := (h₀.add h₁).add h₂
    have heq : (fun x : ℝ => C * k₀^2 * x^0 + (2*C*k₀*D)*x^1 +
          (C*D^2)*x^2) = (fun x : ℝ => C * (k₀ + D*x)^2) := by
      funext x
      ring
    change (fun x : ℝ => C * k₀^2 * x^0 + (2*C*k₀*D)*x^1 +
      (C*D^2)*x^2) =o[atTop] (fun x => Real.exp (c*x)) at hsum
    rw [heq] at hsum
    exact hsum
  have hevent := hpoly.bound (show (0 : ℝ) < 1/2 by norm_num)
  have hevent' := tendsto_natCast_atTop_atTop.eventually hevent
  intro hfreq
  obtain ⟨n, hn, hn'⟩ := (hfreq.and_eventually hevent').exists
  have hepos := Real.exp_pos (c * (n : ℝ))
  simp only [Real.norm_eq_abs, abs_of_pos hepos] at hn'
  have hle := le_abs_self (C * (k₀ + D * (n : ℝ))^2)
  linarith
end CannonPairCost
namespace CannonPairCost
open Metric
theorem separated_level_energy {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (x : ι → X) (Δ : ι → ℝ)
    (r H C E : ℝ) (hr : 0 < r) (hh : 2*C < H) (hE : 0 ≤ E)
    (hsep : ∀ i j, i ≠ j → H*r ≤ dist (x i) (x j))
    (hloc : ∀ i, (Δ i)^2 ≤ E*μ.real (closedBall (x i) (C*r))) :
    ∑ i, (Δ i)^2 ≤ E*μ.real Set.univ := by
  classical
  have hmul (z : X) : ((univ.filter (fun i => z ∈ closedBall (x i) (C*r))).card : ℝ) ≤ 1 := by
    have hc : (univ.filter (fun i => z ∈ closedBall (x i) (C*r))).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      have hd := hsep i j hij
      have hi' := mem_closedBall.mp (mem_filter.mp hi).2
      have hj' := mem_closedBall.mp (mem_filter.mp hj).2
      have ht := dist_triangle (x i) z (x j)
      rw [dist_comm (x i) z] at ht
      have hh' := mul_lt_mul_of_pos_right hh hr
      linarith
    exact_mod_cast hc
  have hm := sum_measure_le_multiplicity μ univ (fun i => closedBall (x i) (C*r))
    (fun _ _ => isClosed_closedBall.measurableSet) hmul
  calc
    _ ≤ ∑ i, E*μ.real (closedBall (x i) (C*r)) := sum_le_sum (fun i _ => hloc i)
    _ = E*∑ i, μ.real (closedBall (x i) (C*r)) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hm) hE
end CannonPairCost
end
namespace CannonNode.SourceConstruction
open Set Metric Finset Filter Topology CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
public abbrev state (g : ℕ) := (S.rule.generation S.root g).state
public abbrev good (v : SourceNode f x₀ ε ell c₀ (B+1) S.kmin) :=
  LiteralGood f (S.Y v) c₀ (radius ell (v.depth+160*(qdim+1)*n)) v.a v.b S.κ
public noncomputable def flow := S.rule.flow S.root S.good
public abbrev center (g : ℕ) (i : Fin (S.flow.size g)) := (S.state g i).center
public abbrev len (g : ℕ) (i : Fin (S.flow.size g)) := (S.state g i).length
public abbrev scale (g : ℕ) := radius ell (S.kmin+160*(qdim+1)*n*g)
public abbrev step (g : ℕ) (i : Fin (S.flow.size (g+1))) := S.rule.probOf (S.rule.generation S.root g) i
lemma state_depth (g : ℕ) (i : Fin (S.flow.size g)) :
    (S.state g i).depth=S.kmin+160*(qdim+1)*n*g := by
  exact (S.rule.generation_depth S.root SourceNode.depth _ S.child_depth g i).trans
    (by rw [S.root_depth])
lemma scale_succ (g : ℕ) : S.scale (g+1)=radius ell (160*(qdim+1)*n)*S.scale g := by
  rw [scale,Nat.mul_succ,← Nat.add_assoc,radius_add]
lemma len_pos (g : ℕ) (i : Fin (S.flow.size g)) : 0 < S.len g i := (S.state g i).length_pos
lemma root_length (i : Fin (S.flow.size 0)) : S.len 0 i=S.root.length := rfl
lemma step_pos (g : ℕ) (i : Fin (S.flow.size (g+1))) : 0 < S.step g i := S.rule.prob_pos _ _
lemma weight_step (g : ℕ) (i : Fin (S.flow.size (g+1))) :
    S.flow.weight (g+1) i=S.step g i*S.flow.weight g (S.flow.parent g i) := rfl
lemma step_linear (g : ℕ) (i : Fin (S.flow.size (g+1))) :
    S.step g i*S.len g (S.flow.parent g i) ≤ Real.exp (-ell*n)*S.len (g+1) i :=
  S.child_linear _ _
lemma step_nested (g : ℕ) (i : Fin (S.flow.size (g+1))) :
    S.len (g+1) i ≤ S.len g (S.flow.parent g i) := S.child_length_le _ _
lemma weight_linear (g : ℕ) (i : Fin (S.flow.size g)) :
    S.root.length*S.flow.weight g i ≤ (Real.exp (-ell*n))^g*S.len g i :=
  S.flow.linear_transition_product S.step S.len S.root.length_pos.le (Real.exp_pos _).le
    S.root_length (fun g i => (S.step_pos g i).le) S.weight_step S.step_linear g i
lemma weight_conditional (g m : ℕ) (i : Fin (S.flow.size (g+m))) :
    S.flow.weight (g+m) i ≤ (Real.exp (-ell*n))^m*
      S.flow.weight g (S.flow.ancestor g m i) := by
  apply S.flow.conditional_weight (Real.exp_pos _).le
  intro j v
  have h := (S.step_linear j v).trans (mul_le_mul_of_nonneg_left (S.step_nested j v)
    (Real.exp_pos _).le)
  have hp : S.step j v ≤ Real.exp (-ell*n) :=
    (mul_le_mul_iff_left₀ (S.len_pos j (S.flow.parent j v))).mp h
  rw [S.weight_step]
  exact mul_le_mul_of_nonneg_right hp (S.flow.nonneg _ _)
lemma center_step (g : ℕ) (i : Fin (S.flow.size (g+1))) :
    dist (S.center (g+1) i) (S.center g (S.flow.parent g i)) ≤ (B+1)*S.scale g := by
  have h := S.child_move ((S.rule.generation S.root g).state (S.flow.parent g i))
    ((Fintype.equivFin (S.rule.Offspring (S.rule.generation S.root g))).symm i).2
  change dist (S.center (g+1) i) (S.center g (S.flow.parent g i)) ≤
    (B+1)*radius ell (S.state g (S.flow.parent g i)).depth at h
  rwa [S.state_depth] at h
lemma centers_separated (hθ : radius ell (160*(qdim+1)*n) < 1/4)
    (hB : 0 ≤ B+1) (hH : 4*(B+1) < H) :
    ∀ g i j, i ≠ j → H*S.scale g ≤ dist (S.center g i) (S.center g j) := by
  apply S.flow.centers_separated S.center S.scale (B+1) H (radius ell (160*(qdim+1)*n))
    (fun g => (radius_pos _ _).le) S.scale_succ
  · have hHp : 0 < H := by linarith only [hB,hH]
    nlinarith only [hθ,hB,hH,hHp]
  · intro i j hij
    change Fin 1 at i j
    exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
  · exact S.center_step
  · intro g i j hp hij
    have hs := S.rule.generation_siblings S.root SourceNode.center
      (fun v => H*radius ell (v.depth+160*(qdim+1)*n))
      (fun v i j hij => (S.child_sep v i j hij).le) g i j hp hij
    change H*radius ell ((S.state g (S.flow.parent g i)).depth+160*(qdim+1)*n) ≤
      dist (S.center (g+1) i) (S.center (g+1) j) at hs
    rw [S.state_depth] at hs
    simpa only [scale,Nat.mul_succ,Nat.add_assoc] using hs
lemma descendant_displacement (hθ : radius ell (160*(qdim+1)*n) < 1/4)
    (hB : 0 ≤ B+1) (g m : ℕ) (i : Fin (S.flow.size (g+m))) :
    dist (S.center (g+m) i) (S.center g (S.flow.ancestor g m i)) ≤ 2*(B+1)*S.scale g := by
  have h := S.flow.descendant_displacement S.center S.scale (B+1) (2*(B+1))
    (radius ell (160*(qdim+1)*n)) (fun g => (radius_pos _ _).le)
    (by nlinarith only [hθ,hB]) S.scale_succ S.center_step g m i
  have hp := mul_nonneg (by linarith only [hB] : 0 ≤ 2*(B+1)) (show 0 ≤ S.scale (g+m) from (radius_pos _ _).le)
  linarith only [h,hp]
lemma step_quadratic (g : ℕ) (i : Fin (S.flow.size (g+1))) :
    S.step g i*Real.exp ((160*(qdim+1)*ell*n)*
      (if S.flow.good g (S.flow.parent g i) then -(1/20:ℝ) else 1/2))*
      (S.len g (S.flow.parent g i))^2 ≤ (S.len (g+1) i)^2 := by
  let v := S.state g (S.flow.parent g i)
  let j := ((Fintype.equivFin (S.rule.Offspring (S.rule.generation S.root g))).symm i).2
  have h := S.child_quadratic v j
  have he (t : ℝ) : Real.exp (-t)*Real.exp t=1 := by rw [← Real.exp_add]; simp
  by_cases hg : S.good v
  · simp only [if_pos hg] at h
    change S.step g i*S.len g (S.flow.parent g i)^2 ≤
      Real.exp (8*(qdim+1)*ell*n)*S.len (g+1) i^2 at h
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(8*(qdim+1)*ell*n))).le
    have heq : (160*(qdim+1)*ell*(n:ℝ))*(-(1/20:ℝ))=-(8*(qdim+1)*ell*n) := by ring
    change S.step g i*Real.exp ((160*(qdim+1)*ell*n)*(if S.good v then _ else _))*_ ≤ _
    rw [if_pos hg,heq]
    calc
      _ = Real.exp (-(8*(qdim+1)*ell*n))*(S.step g i*S.len g (S.flow.parent g i)^2) := by ring
      _ ≤ _ := hh
      _ = _ := by rw [← mul_assoc,he,one_mul]
  · simp only [if_neg hg] at h
    change S.step g i*S.len g (S.flow.parent g i)^2 ≤
      Real.exp (-((80*(qdim+1):ℝ)*ell*n))*S.len (g+1) i^2 at h
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos ((80*(qdim+1):ℝ)*ell*n)).le
    have heq : (160*(qdim+1)*ell*(n:ℝ))*(1/2:ℝ)=(80*(qdim+1):ℝ)*ell*n := by ring
    change S.step g i*Real.exp ((160*(qdim+1)*ell*n)*(if S.good v then _ else _))*_ ≤ _
    rw [if_neg hg,heq]
    calc
      _ = Real.exp ((80*(qdim+1):ℝ)*ell*n)*(S.step g i*S.len g (S.flow.parent g i)^2) := by ring
      _ ≤ _ := hh
      _ = _ := by rw [← mul_assoc, mul_comm (Real.exp _),he,one_mul]
end CannonNode.SourceConstruction
namespace CannonNode.SourceConstruction
open Set Metric Finset MeasureTheory CannonFlow
open scoped Classical
variable {X : Type*} [MetricSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
lemma weight_bound (g : ℕ) (i : Fin (S.flow.size g)) :
    S.flow.weight g i ≤ (Real.exp (-ell*n))^g := by
  have hlen : S.len g i ≤ S.root.length :=
    S.rule.generation_property S.root (fun v => v.length ≤ S.root.length) le_rfl
      (fun v j hv => (S.child_length_le v j).trans hv) g i
  have h := (S.weight_linear g i).trans
    (mul_le_mul_of_nonneg_left hlen (pow_nonneg (Real.exp_pos _).le g))
  rw [mul_comm ((Real.exp (-ell*n))^g) S.root.length] at h
  exact (mul_le_mul_iff_right₀ S.root.length_pos).mp h
lemma len_lt_one (g : ℕ) (i : Fin (S.flow.size g)) : S.len g i < 1 := by
  let v := S.state g i
  change v.b-v.a < 1
  linarith only [v.apos,v.bone]
lemma center_mem (hB : 0 ≤ B+1) (g : ℕ) (i : Fin (S.flow.size g)) :
    S.center g i ∈ closedBall x₀ ε := (S.state g i).center_mem hB
lemma level_energy [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (Cμ E : ℝ) (hE : 0 ≤ E)
    (hB : 0 ≤ B+1) (hc₀ : 0 ≤ c₀)
    (hθ : radius ell (160*(qdim+1)*n) < 1/4) (hH : 4*(B+1) < H)
    (hHμ : 2*(Cμ*c₀) < H)
    (hf : ∀ x ∈ closedBall x₀ ε, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ContinuousOn f (closedBall x (c₀*r)))
    (hpair : ∀ x ∈ closedBall x₀ ε, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∀ y ∈ closedBall x (c₀*r), ∀ z ∈ closedBall x (c₀*r),
        (f y-f z)^2 ≤ E*μ.real (closedBall x (Cμ*(c₀*r)))) :
    ∀ g, ∑ i, (S.len g i)^2 ≤ E*μ.real univ := by
  intro g
  apply CannonPairCost.separated_level_energy μ (S.center g) (S.len g) (S.scale g) H
    (Cμ*c₀) E (radius_pos _ _) hHμ hE (S.centers_separated hθ hB hH g)
  intro i
  let v := S.state g i
  have hr : 0 < S.scale g := radius_pos _ _
  have hsmall : S.scale g ≤ ρ := by
    have hh := S.small v.depth v.lowerDepth
    simpa only [v,S.state_depth] using hh
  have hx := S.center_mem hB g i
  obtain ⟨⟨z,hz,hzv⟩,⟨y,hy,hyv⟩⟩ := ball_extrema (mul_nonneg hc₀ hr.le)
    (hf (S.center g i) hx (S.scale g) hr hsmall)
  have hs : lower f (S.center g i) (c₀*S.scale g) ≤ v.a ∧
      v.b ≤ upper f (S.center g i) (c₀*S.scale g) := by
    simpa only [v,S.state_depth] using v.straddle
  have hlen : S.len g i ≤ f y-f z := by
    change v.b-v.a ≤ _
    rw [hyv,hzv]
    linarith only [hs.1,hs.2]
  have hsq := pow_le_pow_left₀ (S.len_pos g i).le hlen 2
  have hp := hpair _ hx _ hr hsmall y hy z hz
  exact hsq.trans (by simpa only [mul_assoc] using hp)
theorem arbitrarily_late_good (hell : 0 < ell) (hn : 0 < n)
    (E : ℝ) (henergy : ∀ g, ∑ i, (S.len g i)^2 ≤ E) :
    ∀ N : ℕ, ∃ g ≥ N, (1/2:ℝ) ≤ S.flow.goodMass g := by
  apply S.flow.good_levels_of_transitions S.step S.len S.root.length_pos
    (show 0 < (160*(qdim+1):ℝ)*ell*n by positivity)
    S.root_length (fun g i => (S.step_pos g i).le) S.weight_step S.step_quadratic henergy
end CannonNode.SourceConstruction
end
section
section
section
section
open Set Metric Filter Topology
namespace CannonMagnification
theorem preimage_distance_bound {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x z₀ z : X) (r C L e d : ℝ)
    (hr : 0 < r) (hC : 0 ≤ C) (he : 0 < e) (hd : 0 < d)
    (hexp : Expansion h x r C L)
    (hdiam : ∀ y z : X, dist y z ≤ 1)
    (hz₀ : d ≤ dist x z₀) (hz : e ≤ dist z (h z₀)) :
    dist x (h.symm z) ≤ (C/(e*d))*r := by
  have hh := (hexp (h.symm z) z₀).1
  rw [h.apply_symm_apply] at hh
  have h₁ : e*dist x (h.symm z)*d ≤
      dist z (h z₀)*max r (dist x (h.symm z))*max r (dist x z₀) := by
    apply mul_le_mul
    · exact mul_le_mul hz (le_max_right _ _) dist_nonneg (dist_nonneg)
    · exact hz₀.trans (le_max_right _ _)
    · exact hd.le
    · positivity
  have h₂ : C*r*dist (h.symm z) z₀ ≤ C*r := by
    exact (mul_le_mul_of_nonneg_left (hdiam _ _) (mul_nonneg hC hr.le)).trans_eq (mul_one _)
  have hh' := h₁.trans (hh.trans h₂)
  have hh'' : dist x (h.symm z) ≤ (C*r)/(e*d) := by
    apply (le_div_iff₀ (mul_pos he hd)).mpr
    calc
      dist x (h.symm z)*(e*d) = e*dist x (h.symm z)*d := by ring
      _ ≤ C*r := hh'
  exact hh''.trans_eq (by ring)
theorem inverse_lipschitz_on_preimages {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x z w : X) (r C L B : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L) (hexp : Expansion h x r C L)
    (hz : dist x (h.symm z) ≤ B*r) (hw : dist x (h.symm w) ≤ B*r) :
    dist (h.symm z) (h.symm w) ≤ (L*(max 1 B)^2)*r*dist z w := by
  have hb : 0 ≤ max 1 B := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hmax (v : X) (hv : dist x v ≤ B*r) : max r (dist x v) ≤ max 1 B*r := by
    apply max_le
    · simpa using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) B) hr.le
    · exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) B) hr.le)
  have hh := (hexp (h.symm z) (h.symm w)).2
  rw [h.apply_symm_apply,h.apply_symm_apply] at hh
  have hprod : L*dist z w*max r (dist x (h.symm z))*max r (dist x (h.symm w)) ≤
      L*dist z w*(max 1 B*r)*(max 1 B*r) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (hmax _ hz) (mul_nonneg hL dist_nonneg)
    · exact hmax _ hw
    · exact hr.le.trans (le_max_left _ _)
    · positivity
  have hh' : r*dist (h.symm z) (h.symm w) ≤ r*((L*(max 1 B)^2)*r*dist z w) :=
    (hh.trans hprod).trans_eq (by ring)
  exact (mul_le_mul_iff_right₀ hr).mp hh'
theorem image_ball_avoids_puncture {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x z₀ y : X) (r C L d : ℝ)
    (hr : 0 < r) (hL : 0 < L) (_hd : 0 < d) (hrd : r ≤ d/2)
    (hexp : Expansion h x r C L) (hdiam : ∀ y z : X, dist y z ≤ 1)
    (hz₀ : d ≤ dist x z₀) (hy : dist x y ≤ r) :
    d/(2*L) ≤ dist (h y) (h z₀) := by
  have hdone : d ≤ 1 := hz₀.trans (hdiam _ _)
  have hrone : r ≤ 1 := by linarith
  have hfar : d/2 ≤ dist y z₀ := by
    have hh := dist_triangle x y z₀
    linarith
  have hh := (hexp y z₀).2
  rw [max_eq_left hy] at hh
  have hmax : max r (dist x z₀) ≤ 1 := max_le hrone (hdiam _ _)
  have hbound : L*dist (h y) (h z₀)*r*max r (dist x z₀) ≤
      L*dist (h y) (h z₀)*r := by
    exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (mul_one _)
  have heq : dist y z₀ ≤ L*dist (h y) (h z₀) := by
    have hh' : r*dist y z₀ ≤ r*(L*dist (h y) (h z₀)) :=
      (hh.trans hbound).trans_eq (by ring)
    exact (mul_le_mul_iff_right₀ hr).mp hh'
  apply (div_le_iff₀ (mul_pos (by norm_num) hL)).mpr
  nlinarith
end CannonMagnification
end
namespace CannonMagnification
open Set Metric
public def denominator {X : Type*} [MetricSpace X] (x : X) (R : ℝ) (y : X) : ℝ :=
  max R (dist x y)
lemma denominator_triangle {X : Type*} [MetricSpace X] (x y z : X) (R : ℝ) :
    denominator x R z ≤ denominator x R y+dist y z := by
  apply max_le
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
  · exact (dist_triangle x y z).trans (add_le_add (le_max_right _ _) le_rfl)
theorem puncture_bounds {X : Type*} [MetricSpace X] (h : X ≃ₜ X)
    (x z₀ : X) (R C L d : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (hL : 0 < L)
    (hd : 0 < d) (hRone : R ≤ 1) (hz₀ : d ≤ dist x z₀)
    (hdiam : ∀ y z : X, dist y z ≤ 1) (hexp : Expansion h x R C L) :
    (∀ y, dist (h y) (h z₀)*denominator x R y ≤ (C/d)*R) ∧
    (∀ y, denominator x R y ≤ d/2 →
      R ≤ (2*L/d)*dist (h y) (h z₀)*denominator x R y) := by
  constructor
  · intro y
    have hh := (hexp y z₀).1
    have hm : dist (h y) (h z₀)*max R (dist x y)*d ≤
        dist (h y) (h z₀)*max R (dist x y)*max R (dist x z₀) :=
      mul_le_mul_of_nonneg_left (hz₀.trans (le_max_right _ _)) (by positivity)
    have ht : C*R*dist y z₀ ≤ C*R :=
      (mul_le_mul_of_nonneg_left (hdiam y z₀) (mul_nonneg hC hR.le)).trans_eq (mul_one _)
    have hh' := hm.trans (hh.trans ht)
    calc
      _ ≤ C*R/d := (le_div_iff₀ hd).mpr hh'
      _ = _ := by ring
  · intro y hy
    have hxy : dist x y ≤ d/2 := (le_max_right _ _).trans hy
    have hdist : d/2 ≤ dist y z₀ := by linarith only [dist_triangle x y z₀,hz₀,hxy]
    have hh := (hexp y z₀).2
    have hmax : max R (dist x z₀) ≤ 1 := max_le hRone (hdiam _ _)
    have hm : L*dist (h y) (h z₀)*max R (dist x y)*max R (dist x z₀) ≤
        L*dist (h y) (h z₀)*max R (dist x y) :=
      (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (mul_one _)
    have hdR := mul_le_mul_of_nonneg_left hdist hR.le
    have hh' := hdR.trans (hh.trans hm)
    calc
      R ≤ 2*(L*dist (h y) (h z₀)*max R (dist x y))/d :=
        (le_div_iff₀ hd).mpr (by linarith only [hh'])
      _ = _ := by dsimp [denominator]; ring
theorem cost_ball_geometry {X : Type*} [MetricSpace X] (h : X ≃ₜ X)
    (x p p' : X) (R C L U V cutoff A B S t : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) (hL : 0 ≤ L) (hU : 0 < U) (hV : 0 < V)
    (hA : 0 < A) (hB : 0 < B) (hS : 0 < S) (ht : 0 < t) (htone : t ≤ 1)
    (hexp : Expansion h x R C L)
    (hupper : ∀ y, dist (h y) p*denominator x R y ≤ U*R)
    (hlower : ∀ y, denominator x R y ≤ cutoff →
      R ≤ V*dist (h y) p*denominator x R y)
    (hscale : R = dist p' p*t)
    (hfar : 2*A*R ≤ dist p' p)
    (hlocal : U*t ≤ cutoff)
    (hcoef : 2*L*A*U^2 ≤ S)
    (hsmall : 2*V*B*S*t ≤ 1) :
    let z := h.symm p'
    let s := S*t^2
    h.symm '' closedBall p' (A*R) ⊆ closedBall z s ∧
    h '' closedBall z (B*s) ⊆ closedBall p' ((2*C*V^2*B*S)*R) ∧
    closedBall z (B*s) ⊆ closedBall x ((U+B*S)*t) := by
  dsimp only
  let z := h.symm p'
  let δ := dist p' p
  have hδ : 0 < δ := by
    change 0 < dist p' p
    nlinarith only [hscale,hR,ht,dist_nonneg (x:=p') (y:=p)]
  have hz : h z = p' := h.apply_symm_apply _
  have hDznon : 0 < denominator x R z := hR.trans_le (le_max_left _ _)
  have hDz : denominator x R z ≤ U*t := by
    have hh : δ*denominator x R z ≤ δ*(U*t) := by
      calc
        _ ≤ U*R := by simpa only [δ,hz] using hupper z
        _ = _ := by rw [hscale]; dsimp [δ]; ring
    exact (mul_le_mul_iff_right₀ hδ).mp hh
  have htDz : t ≤ V*denominator x R z := by
    have hh : δ*t ≤ δ*(V*denominator x R z) := by
      calc
        _ = R := hscale.symm
        _ ≤ V*dist (h z) p*denominator x R z := hlower z (hDz.trans hlocal)
        _ = _ := by rw [hz]; dsimp [δ]; ring
    exact (mul_le_mul_iff_right₀ hδ).mp hh
  have hrad : 2*(B*(S*t^2)) ≤ denominator x R z := by
    have hh := mul_le_mul_of_nonneg_right hsmall ht.le
    have hh' : V*(2*(B*(S*t^2))) ≤ V*denominator x R z := by
      calc
        _ ≤ t := by nlinarith only [hh]
        _ ≤ _ := htDz
    exact (mul_le_mul_iff_right₀ hV).mp hh'
  constructor
  · rintro y ⟨w,hw,rfl⟩
    let y := h.symm w
    have hy : h y = w := h.apply_symm_apply _
    have hwδ : δ/2 ≤ dist w p := by
      have hh := dist_triangle p' w p
      have hw' := mem_closedBall.mp hw
      rw [dist_comm w p'] at hw'
      dsimp [δ]
      linarith only [hh,hw',hfar]
    have hDy : denominator x R y ≤ 2*U*t := by
      have hDypos : 0 ≤ denominator x R y := hR.le.trans (le_max_left _ _)
      have hh : δ/2*denominator x R y ≤ U*(δ*t) := by
        calc
          _ ≤ dist w p*denominator x R y := mul_le_mul_of_nonneg_right hwδ hDypos
          _ ≤ U*R := by simpa only [hy] using hupper y
          _ = _ := by rw [hscale]
      apply (mul_le_mul_iff_right₀ hδ).mp
      nlinarith only [hh]
    have hh := (hexp y z).2
    change R*dist y z ≤ L*dist (h y) (h z)*denominator x R y*denominator x R z at hh
    rw [hy,hz] at hh
    have hw' := mem_closedBall.mp hw
    have hm : L*dist w p'*denominator x R y*denominator x R z ≤
        L*(A*R)*(2*U*t)*(U*t) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hw' hL
        · exact hDy
        · exact hR.le.trans (le_max_left _ _)
        · positivity
      · exact hDz
      · exact hDznon.le
      · positivity
    have hh' : R*dist y z ≤ R*(2*L*A*U^2*t^2) :=
      (hh.trans hm).trans_eq (by ring)
    have hdist := (mul_le_mul_iff_right₀ hR).mp hh'
    apply mem_closedBall.mpr
    exact hdist.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  constructor
  · rintro w ⟨y,hy,rfl⟩
    have hyz := mem_closedBall.mp hy
    have hDy : denominator x R z/2 ≤ denominator x R y := by
      have hh := denominator_triangle x y z R
      linarith only [hh,hyz,hrad]
    have htDy : t ≤ 2*V*denominator x R y := by
      have hh := mul_le_mul_of_nonneg_left hDy hV.le
      linarith only [hh,htDz]
    have htprod : t^2 ≤ 2*V^2*denominator x R y*denominator x R z := by
      calc
        t^2 = t*t := by ring
        _ ≤ (2*V*denominator x R y)*(V*denominator x R z) :=
          mul_le_mul htDy htDz ht.le (ht.le.trans htDy)
        _ = _ := by ring
    have hh := (hexp y z).1
    change dist (h y) (h z)*denominator x R y*denominator x R z ≤ C*R*dist y z at hh
    rw [hz] at hh
    have hdistnon := dist_nonneg (x:=h y) (y:=p')
    have hm := mul_le_mul_of_nonneg_left htprod hdistnon
    have hE := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*V^2)
    have hradE := mul_le_mul_of_nonneg_left hyz (by positivity : 0 ≤ 2*V^2*C*R)
    have hall : t^2*dist (h y) p' ≤ t^2*((2*C*V^2*B*S)*R) := by
      nlinarith only [hm,hE,hradE]
    exact mem_closedBall.mpr ((mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp hall)
  · intro y hy
    have hyz := mem_closedBall.mp hy
    have hxy := dist_triangle x z y
    rw [dist_comm z y] at hxy
    have hxz : dist x z ≤ U*t := (le_max_right _ _).trans hDz
    have htsq : t^2 ≤ t := by nlinarith only [ht,htone]
    have hm := mul_le_mul_of_nonneg_left htsq (by positivity : 0 ≤ B*S)
    apply mem_closedBall.mpr
    rw [dist_comm]
    nlinarith only [hxy,hxz,hyz,hm]
end CannonMagnification
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.AnnularPatternDistance ===
section
section
section
section
noncomputable section
section
section
section
section
section
section
namespace CannonMagnification
open Set Metric
lemma annular_pattern_distance {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x y z : X) (R θ C L a d P : ℝ)
    (hR : 0 < R) (hθ : 0 ≤ θ) (ha : 0 < a) (hC : 0 ≤ C)
    (hexp : Expansion h x R C L)
    (hy : a*R ≤ dist x y) (hz : a*R ≤ dist x z)
    (hyz : dist y z ≤ d*θ*R) (hcoef : C*d ≤ P*a^2) :
    dist (h y) (h z) ≤ P*θ := by
  have hprod : a^2*R^2 ≤ max R (dist x y)*max R (dist x z) := by
    calc
      _ = (a*R)*(a*R) := by ring
      _ ≤ _ := mul_le_mul (hy.trans (le_max_right _ _)) (hz.trans (le_max_right _ _))
        (mul_nonneg ha.le hR.le) (hR.le.trans (le_max_left _ _))
  have hh := (mul_le_mul_of_nonneg_left hprod (dist_nonneg (x := h y) (y := h z))).trans
    (by simpa only [mul_assoc] using (hexp y z).1)
  have hCdist := mul_le_mul_of_nonneg_left hyz (mul_nonneg hC hR.le)
  have hcoeff := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hθ (sq_nonneg R))
  apply (mul_le_mul_iff_left₀ (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hR))).mp
  nlinarith only [hh,hCdist,hcoeff]
lemma inverse_ball_criterion {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x y z : X) (R C L d s : ℝ)
    (hR : 0 < R) (hL : 0 ≤ L) (hd : 0 < d) (hs : 0 ≤ s)
    (hexp : Expansion h x R C L)
    (hcoef : L*s*denominator x R y*(denominator x R y+d) < R*d)
    (hyz : dist (h y) (h z) ≤ s) : dist y z < d := by
  by_contra hh
  have hdd : d ≤ dist y z := le_of_not_gt hh
  have hD : 0 < denominator x R y := hR.trans_le (le_max_left _ _)
  have hDz : 0 ≤ denominator x R z := hR.le.trans (le_max_left _ _)
  have htri := denominator_triangle x y z R
  have hscale : denominator x R z*d ≤ (denominator x R y+d)*dist y z := by
    have hh := mul_le_mul_of_nonneg_right htri hd.le
    have hh' := mul_le_mul_of_nonneg_left hdd hD.le
    nlinarith only [hh,hh']
  have he := (hexp y z).2
  change R*dist y z ≤ L*dist (h y) (h z)*denominator x R y*denominator x R z at he
  have he' := mul_le_mul_of_nonneg_right he hd.le
  have hu := mul_le_mul_of_nonneg_left hyz hL
  have hu' := mul_le_mul_of_nonneg_right hu (mul_nonneg hD.le (mul_nonneg hDz hd.le))
  have hv := mul_le_mul_of_nonneg_left hscale (mul_nonneg (mul_nonneg hL hs) hD.le)
  have hc := mul_lt_mul_of_pos_right hcoef (hd.trans_le hdd)
  nlinarith only [he',hu',hv,hc]
lemma pattern_ball_containment {X : Type*} [MetricSpace X]
    (h : X ≃ₜ X) (x y : X) (R θ C L B c p : ℝ)
    (hR : 0 < R) (hθ : 0 < θ) (hL : 0 ≤ L) (hB : 1 ≤ B)
    (hc : 0 < c) (hp : 0 ≤ p) (hsmall : c*θ ≤ 1)
    (hexp : Expansion h x R C L) (hy : dist x y ≤ B*R)
    (hcoef : L*p*B*(B+1) < c) :
    closedBall (h y) (p*θ) ⊆ h '' ball y (c*θ*R) := by
  intro z hz
  refine ⟨h.symm z,?_,h.apply_symm_apply z⟩
  have hD : denominator x R y ≤ B*R := max_le (by nlinarith only [hB,hR]) hy
  have hDnon : 0 ≤ denominator x R y := hR.le.trans (le_max_left _ _)
  have hDplus : denominator x R y+c*θ*R ≤ (B+1)*R := by
    have hm := mul_le_mul_of_nonneg_right hsmall hR.le
    linarith only [hD,hm]
  have hco : L*(p*θ)*denominator x R y*(denominator x R y+c*θ*R) < R*(c*θ*R) := by
    have hmul : L*(p*θ)*denominator x R y*(denominator x R y+c*θ*R) ≤
        L*(p*θ)*(B*R)*((B+1)*R) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hD (by positivity)
      · exact hDplus
      · positivity
      · positivity
    have hh := mul_lt_mul_of_pos_right hcoef (mul_pos hθ (sq_pos_of_pos hR))
    nlinarith only [hmul,hh]
  have hh := inverse_ball_criterion h x y (h.symm z) R C L (c*θ*R) (p*θ)
    hR hL (by positivity) (by positivity) hexp hco (by
      rw [h.apply_symm_apply,dist_comm]
      exact mem_closedBall.mp hz)
  simpa only [mem_ball,dist_comm] using hh
lemma net_pattern_ball {X : Type*} [MetricSpace X] (c z : X) (e : ℝ)
    (he : 0 ≤ e) (hcz : dist c z ≤ e) :
    closedBall c (e/2) ⊆ closedBall z (3*e) ∧
    closedBall z (3*e) ⊆ closedBall c (10*e) := by
  constructor
  · intro w hw
    have hdist := dist_triangle w c z
    have hw' := mem_closedBall.mp hw
    exact mem_closedBall.mpr (by linarith only [hdist,hw',hcz,he])
  · intro w hw
    have hdist := dist_triangle w z c
    have hw' := mem_closedBall.mp hw
    rw [dist_comm z c] at hdist
    exact mem_closedBall.mpr (by linarith only [hdist,hw',hcz,he])
end CannonMagnification
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Flows.Oscillation ===
section
section
section
section
noncomputable section
section
section
section
section
section
namespace CannonNode
open Set Metric CannonMagnification
theorem good_candidate_pattern {X : Type*} [MetricSpace X] [ProperSpace X]
    {ι : Type*} [Fintype ι] (net : ι → X) (f : X → ℝ) (Ω : Set X)
    (h : X ≃ₜ X) (x : X) (y : Bool → X)
    (R θ A B c₀ cIn cPat CE LE gap δ : ℝ)
    (hR : 0 < R) (hθ : 0 < θ) (hA : 2 < A) (hB : 1 ≤ B)
    (hc₀ : 0 < c₀) (_hcIn : 0 < cIn) (hcPat : 0 < cPat)
    (hCE : 0 ≤ CE) (hLE : 0 ≤ LE) (hsmall : c₀*θ ≤ 1)
    (hinner : cIn ≤ c₀) (hinner2 : 2 ≤ c₀)
    (hcoef₁ : CE*cIn ≤ (cPat/2)*(A-2)^2)
    (hcoef₂ : LE*(10*cPat)*B*(B+1) < c₀)
    (hexp : Expansion h x R CE LE)
    (hloc : ∀ s, (A-1)*R ≤ dist x (y s) ∧ dist x (y s) ≤ B*R)
    (hΩ : ∀ s, closedBall (y s) (c₀*θ*R) ⊆ Ω)
    (hf : ContinuousOn f Ω)
    (hnet : ∀ z, ∃ i, dist z (net i) ≤ cPat*θ)
    (hpaths : ∀ s u v, u ∈ closedBall (y s) (2*θ*R) →
      v ∈ closedBall (y s) (2*θ*R) →
      JoinedIn (ball (y s) (cIn*θ*R)) u v)
    (hgap : ∀ s, gap ≤ upper f (y s) (2*θ*R)-lower f (y s) (2*θ*R))
    (hsep : upper f (y false) (c₀*θ*R)+δ ≤ lower f (y true) (c₀*θ*R)) :
    ∃ pat : Bool → ι, ∃ v₀ v₁ : Bool → X, ∃ γ : ∀ s, Path (v₀ s) (v₁ s),
      (∀ s, range (γ s) ⊆ closedBall (net (pat s)) (3*cPat*θ)) ∧
      (∀ s, gap ≤ f (h.symm (v₁ s))-f (h.symm (v₀ s))) ∧
      (∀ s, closedBall (net (pat s)) (3*cPat*θ) ⊆ h '' ball (y s) (c₀*θ*R)) ∧
      ∀ z ∈ closedBall (net (pat false)) (3*cPat*θ),
        ∀ w ∈ closedBall (net (pat true)) (3*cPat*θ),
          f (h.symm z)+δ ≤ f (h.symm w) := by
  classical
  have hr : 0 < θ*R := mul_pos hθ hR
  have hinnerball (s : Bool) : closedBall (y s) (2*θ*R) ⊆ closedBall (y s) (c₀*θ*R) :=
    closedBall_subset_closedBall (by nlinarith only [hinner2,hr])
  have hfc (s : Bool) := hf.mono (hΩ s)
  have hext (s : Bool) := ball_extrema (by positivity : 0 ≤ 2*θ*R) ((hfc s).mono (hinnerball s))
  choose v hv hvval using fun s => (hext s).1
  choose w hw hwval using fun s => (hext s).2
  have hp (s : Bool) := hpaths s (v s) (w s) (hv s) (hw s)
  choose π hπ using hp
  choose idx hidx using fun s => hnet (h (y s))
  let γ : ∀ s, Path (h (v s)) (h (w s)) := fun s => (π s).map h.continuous
  have hsmall' : cIn*θ ≤ 1 := (mul_le_mul_of_nonneg_right hinner hθ.le).trans hsmall
  have himage (s : Bool) : range (γ s) ⊆ closedBall (h (y s)) (cPat*θ/2) := by
    rintro z ⟨t,rfl⟩
    have hyt : dist (y s) (π s t) ≤ cIn*θ*R := by
      have hh := hπ s t
      change dist (π s t) (y s) < cIn*θ*R at hh
      simpa only [dist_comm] using hh.le
    have hyt' := dist_triangle x (π s t) (y s)
    rw [dist_comm (π s t) (y s)] at hyt'
    have hlow : (A-2)*R ≤ dist x (π s t) := by
      have hm := mul_le_mul_of_nonneg_right hsmall' hR.le
      nlinarith only [(hloc s).1,hyt,hyt',hm]
    have hh := annular_pattern_distance h x (y s) (π s t) R θ CE LE (A-2) cIn (cPat/2)
      hR hθ.le (by linarith only [hA]) hCE hexp
      (by nlinarith only [(hloc s).1,hR]) hlow hyt hcoef₁
    change dist (h (π s t)) (h (y s)) ≤ cPat*θ/2
    rw [dist_comm]
    nlinarith only [hh]
  have hcont (s : Bool) : closedBall (h (y s)) (10*(cPat*θ)) ⊆ h '' ball (y s) (c₀*θ*R) := by
    simpa only [mul_assoc] using pattern_ball_containment h x (y s) R θ CE LE B c₀ (10*cPat)
      hR hθ hLE hB hc₀ (by positivity) hsmall hexp (hloc s).2 hcoef₂
  have hb (s : Bool) := net_pattern_ball (h (y s)) (net (idx s)) (cPat*θ)
    (mul_nonneg hcPat.le hθ.le) (hidx s)
  refine ⟨idx,fun s => h (v s),fun s => h (w s),γ,?_,?_,?_,?_⟩
  · intro s
    simpa only [mul_assoc] using (himage s).trans (hb s).1
  · intro s
    simp only [h.symm_apply_apply]
    rw [hvval s,hwval s]
    exact hgap s
  · intro s
    simpa only [mul_assoc] using (hb s).2.trans (hcont s)
  · intro z hz w hw'
    have hz' : h.symm z ∈ closedBall (y false) (c₀*θ*R) := by
      have hh := (hb false).2 (by simpa only [mul_assoc] using hz)
      obtain ⟨v,hv,hvz⟩ := hcont false hh
      rw [← hvz,h.symm_apply_apply]
      exact ball_subset_closedBall hv
    have hw' : h.symm w ∈ closedBall (y true) (c₀*θ*R) := by
      have hh := (hb true).2 (by simpa only [mul_assoc] using hw')
      obtain ⟨v,hv,hvw⟩ := hcont true hh
      rw [← hvw,h.symm_apply_apply]
      exact ball_subset_closedBall hv
    linarith only [(ball_range (hfc false) hz').2,hsep,(ball_range (hfc true) hw').1]
end CannonNode
end
namespace CannonNode
open Set Metric CannonCapacity CannonMagnification
lemma clip_difference_le {a b l u : ℝ} (hab : a ≤ b) (hlu : l ≤ u) :
    clip a b u-clip a b l ≤ u-l := by
  rw [clip_difference hab hlu]
  apply max_le (sub_nonneg.mpr hlu)
  linarith only [min_le_right b u, le_max_right a l]
namespace SourceConstruction
open scoped Classical
variable {X : Type*} [MetricSpace X] [ProperSpace X] {f : X → ℝ} {x₀ : X}
  {ε ell c₀ A B H ρ : ℝ} {qdim n : ℕ}
variable (S : SourceConstruction f x₀ ε ell c₀ A B H ρ qdim n)
theorem node_pattern {ι : Type*} [Fintype ι] (net : ι → X)
    (Ω : Set X) (hf : ContinuousOn f Ω) (hloc : closedBall x₀ (2*ε) ⊆ Ω)
    (L CE LE cPat : ℝ) (hL : 1 ≤ L) (hCE : 0 ≤ CE) (hLE : 0 ≤ LE)
    (hcPat : 0 < cPat) (hA : 2 < A) (hB : 0 ≤ B) (hc₀ : 2*L ≤ c₀)
    (hcoef₁ : CE*(2*L) ≤ (cPat/2)*(A-2)^2)
    (hcoef₂ : LE*(10*cPat)*(B+1)*(B+2) < c₀)
    (hsmall : (B+2)*ρ ≤ ε)
    (hnet : ∀ z, ∃ i, dist z (net i) ≤ cPat*radius ell (160*(qdim+1)*n))
    (hpaths : ∀ x u w : X, ∀ r : ℝ, 0 < r → dist u x ≤ r → dist w x ≤ r →
      JoinedIn (ball x (L*r)) u w)
    (v : SourceNode f x₀ ε ell c₀ (B+1) S.kmin) (hv : S.good v)
    (h : X ≃ₜ X) (hexp : Expansion h v.center (radius ell v.depth) CE LE) :
    ∃ pat : Bool → ι, ∃ v₀ v₁ : Bool → X, ∃ γ : ∀ s, Path (v₀ s) (v₁ s),
      (∀ s, range (γ s) ⊆ closedBall (net (pat s)) (3*cPat*radius ell (160*(qdim+1)*n))) ∧
      (∀ s, S.κ*v.length ≤ f (h.symm (v₁ s))-f (h.symm (v₀ s))) ∧
      (∀ s, ∃ y ∈ S.Y v,
        closedBall (net (pat s)) (3*cPat*radius ell (160*(qdim+1)*n)) ⊆
          h '' ball y (c₀*radius ell (v.depth+160*(qdim+1)*n))) ∧
      ∀ z ∈ closedBall (net (pat false)) (3*cPat*radius ell (160*(qdim+1)*n)),
        ∀ w ∈ closedBall (net (pat true)) (3*cPat*radius ell (160*(qdim+1)*n)),
          f (h.symm z)+v.length/4 ≤ f (h.symm w) := by
  classical
  let θ := radius ell (160*(qdim+1)*n)
  let R := radius ell v.depth
  have hθ : 0 < θ := radius_pos _ _
  have hR : 0 < R := radius_pos _ _
  have hc₂ : 2 ≤ c₀ := (by linarith only [hL] : 2 ≤ 2*L).trans hc₀
  have hc : 0 < c₀ := by linarith only [hc₂]
  have hB' : 0 ≤ B+1 := by linarith only [hB]
  have hθsmall : c₀*θ ≤ 1 := S.pattern_small
  have hgeom (y : S.Y v) : (A-1)*R ≤ dist v.center y ∧ dist v.center y ≤ (B+1)*R := by
    simpa only [dist_comm] using S.Yloc v y y.property
  have hyΩ (y : S.Y v) : closedBall (y:X) (c₀*θ*R) ⊆ Ω := by
    intro z hz
    apply hloc
    rw [mem_closedBall] at hz ⊢
    have ht := dist_triangle z y v.center
    have ht' := dist_triangle z v.center x₀
    have hy := (S.Yloc v y y.property).2
    have hx := mem_closedBall.mp (v.center_mem hB')
    have hsm := mul_le_mul_of_nonneg_right hθsmall hR.le
    have hrho := mul_le_mul_of_nonneg_left (S.small v.depth v.lowerDepth)
      (by linarith only [hB] : 0 ≤ B+2)
    change (B+2)*R ≤ (B+2)*ρ at hrho
    linarith only [hz,ht,ht',hy,hx,hsm,hrho,hsmall]
  have hinner (y : S.Y v) : lower f (y:X) (2*θ*R) ≤ upper f y (2*θ*R) :=
    lower_le_upper (by positivity) ((hf.mono (hyΩ y)).mono
      (closedBall_subset_closedBall (by nlinarith only [hc₂,mul_pos hθ hR])))
  obtain ⟨i,j,hgi,hgj,hsep⟩ := hv
  simp only [radius_add] at hgi hgj hsep
  have hgi' : S.κ*v.length ≤ upper f (i:X) (2*θ*R)-lower f i (2*θ*R) := by
    apply hgi.trans
    simpa only [θ, R, mul_assoc] using clip_difference_le
      (show v.a ≤ v.a+(v.b-v.a)/4 by linarith only [v.ab]) (hinner i)
  have hgj' : S.κ*v.length ≤ upper f (j:X) (2*θ*R)-lower f j (2*θ*R) := by
    apply hgj.trans
    simpa only [θ, R, mul_assoc] using clip_difference_le
      (show v.a+3*(v.b-v.a)/4 ≤ v.b by linarith only [v.ab]) (hinner j)
  let y : Bool → X := fun s => if s then j else i
  have hy (s : Bool) : y s ∈ S.Y v := by cases s <;> exact Subtype.property _
  have hyloc (s : Bool) : (A-1)*R ≤ dist v.center (y s) ∧ dist v.center (y s) ≤ (B+1)*R := by
    cases s <;> exact hgeom _
  have hgap (s : Bool) : S.κ*v.length ≤ upper f (y s) (2*θ*R)-lower f (y s) (2*θ*R) := by
    cases s
    · exact hgi'
    · exact hgj'
  have hsep' : upper f (y false) (c₀*θ*R)+v.length/4 ≤ lower f (y true) (c₀*θ*R) := by
    simpa only [θ, R, y, Bool.false_eq_true, ↓reduceIte, SourceNode.length, mul_assoc] using hsep
  obtain ⟨pat,v₀,v₁,γ,hγ,hvar,hball,hrange⟩ := good_candidate_pattern net f Ω h v.center y
    R θ A (B+1) c₀ (2*L) cPat CE LE (S.κ*v.length) (v.length/4) hR hθ hA
    (by linarith only [hB]) hc (by linarith only [hL]) hcPat hCE hLE hθsmall
    hc₀ hc₂ hcoef₁ (by convert hcoef₂ using 1; ring) hexp hyloc
    (fun s => by cases s <;> exact hyΩ _) hf hnet
    (fun s u w hu hw => by
      simpa only [mul_assoc, mul_left_comm L 2] using
        hpaths (y s) u w (2*θ*R) (by positivity) (mem_closedBall.mp hu) (mem_closedBall.mp hw))
    hgap hsep'
  refine ⟨pat,v₀,v₁,γ,hγ,hvar,?_,hrange⟩
  intro s
  refine ⟨y s,hy s,?_⟩
  simpa only [θ, R, radius_add,mul_assoc] using hball s
end SourceConstruction
end CannonNode
end
section
namespace CannonNode
theorem exists_flow_constants {Lp CE LE Cμ : ℝ}
    (hLp : 1 ≤ Lp) (hCE : 0 < CE) (hLE : 0 < LE) (_hCμ : 0 ≤ Cμ) :
    ∃ c₀ A B₀ cPat H : ℝ,
      2*Lp+2 < c₀ ∧ A=4*Lp*c₀+20 ∧ B₀=A+10 ∧
      cPat=2*CE*(2*Lp)/(A-2)^2 ∧ 0 < cPat ∧
      12*cPat*(B₀+2)^2*LE < c₀ ∧
      max (4*(B₀+1)) (max (4*Cμ*c₀) 2) < H := by
  let cIn := 2*Lp
  have hcin : 2 ≤ cIn := by dsimp [cIn]; linarith only [hLp]
  let c₀ := 100*CE*LE*cIn+cIn+3
  have hc₀ : cIn+2 < c₀ := by
    dsimp [c₀]
    have hh : 0 < CE*LE*cIn := by positivity
    nlinarith only [hh]
  have hc₀pos : 0 < c₀ := by linarith only [hc₀,hcin]
  let A := 4*Lp*c₀+20
  have hA : 20 < A := by
    have hh : 0 < 4*Lp*c₀ := by positivity
    dsimp [A]
    linarith only [hh]
  let B₀ := A+10
  let cPat := 2*CE*cIn/(A-2)^2
  have hd : 0 < (A-2)^2 := sq_pos_of_pos (by linarith only [hA])
  have hratio : (B₀+2)^2 ≤ 4*(A-2)^2 := by
    have hh : 0 ≤ A-2 := by linarith only [hA]
    have hh' : 0 ≤ B₀+2 := by dsimp [B₀]; linarith only [hA]
    have hu : B₀+2 ≤ 2*(A-2) := by dsimp [B₀]; linarith only [hA]
    have hz := pow_le_pow_left₀ hh' hu 2
    nlinarith only [hz]
  have hmargin : 12*cPat*(B₀+2)^2*LE < c₀ := by
    have hco : 0 < 24*CE*cIn*LE := by positivity
    have hmul := mul_le_mul_of_nonneg_left hratio hco.le
    have hc : 96*CE*cIn*LE < c₀ := by
      dsimp [c₀]
      have hh : 0 < CE*LE*cIn := by positivity
      nlinarith only [hh,hcin]
    have hc' := mul_lt_mul_of_pos_right hc hd
    have heq : 12*cPat*(B₀+2)^2*LE = (24*CE*cIn*LE*(B₀+2)^2)/(A-2)^2 := by
      dsimp [cPat]
      ring
    rw [heq]
    apply (div_lt_iff₀ hd).mpr
    nlinarith only [hmul,hc']
  refine ⟨c₀,A,B₀,cPat,max (4*(B₀+1)) (max (4*Cμ*c₀) 2)+1,
    hc₀,rfl,rfl,rfl,div_pos (by positivity) hd,hmargin,?_⟩
  linarith
end CannonNode
end
section
open Set MeasureTheory
open scoped BigOperators
namespace CannonCrossEnergy
theorem weighted_interval_cover {ι : Type*} [Fintype ι]
    (L U w : ι → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hLU : ∀ i, L i ≤ U i) (hw : ∀ i, 0 ≤ w i)
    (hcover : ∀ t ∈ Icc a b,
      c ≤ ∑ i, (Icc (L i) (U i)).indicator (fun _ : ℝ => w i) t) :
    c * (b - a) ≤ ∑ i, w i * (U i - L i) := by
  have hint (l u v : ℝ) : Integrable ((Icc l u).indicator (fun _ : ℝ => v)) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hle : (Icc a b).indicator (fun _ : ℝ => c) ≤
      fun t => ∑ i, (Icc (L i) (U i)).indicator (fun _ : ℝ => w i) t := by
    intro t
    by_cases ht : t ∈ Icc a b
    · simpa [Set.indicator_of_mem ht] using hcover t ht
    · rw [Set.indicator_of_notMem ht]
      exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => hw i) _)
  have hi := integral_mono (hint a b c)
    (integrable_finsetSum _ (fun i _ => hint (L i) (U i) (w i))) hle
  rw [integral_finsetSum _ (fun i _ => hint (L i) (U i) (w i))] at hi
  simpa only [integral_indicator_const _ measurableSet_Icc, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hLU _)), smul_eq_mul, mul_comm] using hi
end CannonCrossEnergy
namespace CannonCrossEnergy
variable {X : Type*} [TopologicalSpace X]
public def oscillation (f : X → ℝ) (A : Set X) : ℝ :=
  sSup (f '' A) - sInf (f '' A)
public def rangeInterval (f : X → ℝ) (A : Set X) : Set ℝ :=
  Icc (sInf (f '' A)) (sSup (f '' A))
lemma mem_rangeInterval {f : X → ℝ} {A : Set X} (hf : Continuous f)
    (hA : IsCompact A) {x : X} (hx : x ∈ A) : f x ∈ rangeInterval f A := by
  have hc := hA.image hf
  exact ⟨csInf_le hc.bddBelow (mem_image_of_mem f hx),
    le_csSup hc.bddAbove (mem_image_of_mem f hx)⟩
lemma oscillation_nonneg {f : X → ℝ} {A : Set X} (hf : Continuous f)
    (hA : IsCompact A) (hne : A.Nonempty) : 0 ≤ oscillation f A := by
  exact sub_nonneg.mpr (csInf_le_csSup (hne.image f)
    (hA.image hf).bddBelow (hA.image hf).bddAbove)
lemma rangeInterval_eq_image {f : X → ℝ} {A : Set X} (hf : Continuous f)
    (hA : IsCompact A) (hne : A.Nonempty) (hcon : IsPreconnected A) :
    rangeInterval f A = f '' A := by
  apply le_antisymm
  · exact (hcon.image f hf.continuousOn).ordConnected.out
      ((hA.image hf).sInf_mem (hne.image f)) ((hA.image hf).sSup_mem (hne.image f))
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_rangeInterval hf hA hx
theorem level_continuum_cover {ι : Type*} [Fintype ι]
    (C : ι → Set X) (hC : ∀ i, IsCompact (C i))
    (hne : ∀ i, (C i).Nonempty) (f w : X → ℝ)
    (hf : Continuous f) (hw : Continuous w) (D : Set X)
    (hD : IsCompact D) (hDne : D.Nonempty) (hDcon : IsPreconnected D)
    (hcover : ∀ x ∈ D, ∃ i, x ∈ C i) (t : ℝ) (hlevel : ∀ x ∈ D, f x = t) :
    oscillation w D ≤ ∑ i, (rangeInterval f (C i)).indicator
      (fun _ : ℝ => oscillation w (C i)) t := by
  classical
  let weights : ι → ℝ := fun i => if t ∈ rangeInterval f (C i) then 1 else 0
  have hweights : ∀ i, 0 ≤ weights i := by
    intro i
    dsimp [weights]
    split_ifs <;> norm_num
  have hrange : ∀ v ∈ rangeInterval w D,
      1 ≤ ∑ i, (rangeInterval w (C i)).indicator (fun _ : ℝ => weights i) v := by
    intro v hv
    rw [rangeInterval_eq_image hw hD hDne hDcon] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨i, hi⟩ := hcover x hx
    have hti : t ∈ rangeInterval f (C i) := by
      rw [← hlevel x hx]
      exact mem_rangeInterval hf (hC i) hi
    have hwi : w x ∈ rangeInterval w (C i) := mem_rangeInterval hw (hC i) hi
    calc
      1 = (rangeInterval w (C i)).indicator (fun _ : ℝ => weights i) (w x) := by
        simp [Set.indicator_of_mem hwi, weights, hti]
      _ ≤ ∑ j, (rangeInterval w (C j)).indicator (fun _ : ℝ => weights j) (w x) :=
        Finset.single_le_sum (f := fun j => (rangeInterval w (C j)).indicator
          (fun _ : ℝ => weights j) (w x)) (fun j _ => Set.indicator_nonneg
          (fun _ _ => hweights j) (w x)) (Finset.mem_univ i)
  have h := weighted_interval_cover
    (fun i => sInf (w '' C i)) (fun i => sSup (w '' C i)) weights
    (sInf (w '' D)) (sSup (w '' D)) 1
    (sub_nonneg.mp (oscillation_nonneg hw hD hDne))
    (fun i => sub_nonneg.mp (oscillation_nonneg hw (hC i) (hne i)))
    hweights hrange
  simp only [one_mul] at h
  change oscillation w D ≤ _ at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : t ∈ rangeInterval f (C i)
  · simp [weights, ht, oscillation]
  · simp [weights, ht]
theorem finite_cell_level_comparison {ι : Type*} [Fintype ι]
    (C : ι → Set X) (hC : ∀ i, IsCompact (C i))
    (hne : ∀ i, (C i).Nonempty) (K : Set X)
    (hcover : ∀ x ∈ K, ∃ i, x ∈ C i)
    (f w : X → ℝ) (hf : Continuous f) (hw : Continuous w)
    (a b b₀ : ℝ) (hab : a ≤ b)
    (hlevels : ∀ t ∈ Icc a b, ∃ D : Set X,
      IsCompact D ∧ D.Nonempty ∧ IsPreconnected D ∧ D ⊆ K ∧
      (∀ x ∈ D, f x = t) ∧ b₀ ≤ oscillation w D) :
    b₀ * (b - a) ≤ ∑ i, oscillation f (C i) * oscillation w (C i) := by
  have hpoint : ∀ t ∈ Icc a b,
      b₀ ≤ ∑ i, (rangeInterval f (C i)).indicator
        (fun _ : ℝ => oscillation w (C i)) t := by
    intro t ht
    obtain ⟨D, hD, hDne, hDcon, hDK, hlevel, hwD⟩ := hlevels t ht
    exact hwD.trans (level_continuum_cover C hC hne f w hf hw D hD hDne hDcon
      (fun x hx => hcover x (hDK hx)) t hlevel)
  have h := weighted_interval_cover
    (fun i => sInf (f '' C i)) (fun i => sSup (f '' C i))
    (fun i => oscillation w (C i)) a b b₀ hab
    (fun i => sub_nonneg.mp (oscillation_nonneg hf (hC i) (hne i)))
    (fun i => oscillation_nonneg hw (hC i) (hne i)) hpoint
  simpa only [oscillation, mul_comm] using h
end CannonCrossEnergy
namespace CannonCrossEnergy
open Filter Topology
theorem no_vanishing_cross_energy {X : Type*} [TopologicalSpace X]
    (I : ℕ → Type*) [∀ n, Fintype (I n)]
    (C : ∀ n, I n → Set X) (hC : ∀ n i, IsCompact (C n i))
    (hCn : ∀ n i, (C n i).Nonempty) (K : Set X)
    (hcover : ∀ n x, x ∈ K → ∃ i, x ∈ C n i)
    (f w : ℕ → X → ℝ) (hf : ∀ n, Continuous (f n)) (hw : ∀ n, Continuous (w n))
    (a b q : ℝ) (hab : a < b) (hq : 0 < q)
    (hlevels : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∃ D : Set X,
      IsCompact D ∧ D.Nonempty ∧ IsPreconnected D ∧ D ⊆ K ∧
      (∀ x ∈ D, f n x = t) ∧ q ≤ oscillation (w n) D)
    (hfe : Tendsto (fun n => ∑ i, (oscillation (f n) (C n i))^2) atTop (𝓝 0))
    (hwe : Tendsto (fun n => ∑ i, (oscillation (w n) (C n i))^2) atTop (𝓝 0)) :
    False := by
  have he := hfe.mul hwe
  simp only [mul_zero] at he
  have hlow : (q*(b-a))^2 ≤ (0:ℝ) := by
    apply ge_of_tendsto he
    filter_upwards [hlevels] with n hn
    have hsum := finite_cell_level_comparison (C n) (hC n) (hCn n) K
      (hcover n) (f n) (w n) (hf n) (hw n) a b q hab.le hn
    calc
      (q*(b-a))^2 ≤ (∑ i, oscillation (f n) (C n i)*oscillation (w n) (C n i))^2 :=
        pow_le_pow_left₀ (mul_nonneg hq.le (sub_nonneg.mpr hab.le)) hsum 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  exact (not_le_of_gt (sq_pos_of_pos (mul_pos hq (sub_pos.mpr hab)))) hlow
end CannonCrossEnergy
namespace CannonCrossEnergyLocal
variable {X : Type*} [TopologicalSpace X]
open CannonCrossEnergy
lemma mem_rangeInterval {f : X → ℝ} {A : Set X} (hf : ContinuousOn f A)
    (hA : IsCompact A) {x : X} (hx : x ∈ A) : f x ∈ rangeInterval f A := by
  have hc := hA.image_of_continuousOn hf
  exact ⟨csInf_le hc.bddBelow (mem_image_of_mem f hx),
    le_csSup hc.bddAbove (mem_image_of_mem f hx)⟩
lemma oscillation_nonneg {f : X → ℝ} {A : Set X} (hf : ContinuousOn f A)
    (hA : IsCompact A) (hne : A.Nonempty) : 0 ≤ oscillation f A := by
  exact sub_nonneg.mpr (csInf_le_csSup (hne.image f)
    (hA.image_of_continuousOn hf).bddBelow (hA.image_of_continuousOn hf).bddAbove)
lemma rangeInterval_eq_image {f : X → ℝ} {A : Set X} (hf : ContinuousOn f A)
    (hA : IsCompact A) (hne : A.Nonempty) (hcon : IsPreconnected A) :
    rangeInterval f A = f '' A := by
  apply le_antisymm
  · exact (hcon.image f hf).ordConnected.out
      ((hA.image_of_continuousOn hf).sInf_mem (hne.image f)) ((hA.image_of_continuousOn hf).sSup_mem (hne.image f))
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_rangeInterval hf hA hx
theorem level_continuum_cover {ι : Type*} [Fintype ι]
    (C : ι → Set X) (hC : ∀ i, IsCompact (C i))
    (hne : ∀ i, (C i).Nonempty) (f w : X → ℝ)
    (S : Set X) (hCS : ∀ i, C i ⊆ S)
    (hf : ContinuousOn f S) (hw : ContinuousOn w S) (D : Set X) (hDS : D ⊆ S)
    (hD : IsCompact D) (hDne : D.Nonempty) (hDcon : IsPreconnected D)
    (hcover : ∀ x ∈ D, ∃ i, x ∈ C i) (t : ℝ) (hlevel : ∀ x ∈ D, f x = t) :
    oscillation w D ≤ ∑ i, (rangeInterval f (C i)).indicator
      (fun _ : ℝ => oscillation w (C i)) t := by
  classical
  let weights : ι → ℝ := fun i => if t ∈ rangeInterval f (C i) then 1 else 0
  have hweights : ∀ i, 0 ≤ weights i := by
    intro i
    dsimp [weights]
    split_ifs <;> norm_num
  have hrange : ∀ v ∈ rangeInterval w D,
      1 ≤ ∑ i, (rangeInterval w (C i)).indicator (fun _ : ℝ => weights i) v := by
    intro v hv
    rw [rangeInterval_eq_image (hw.mono hDS) hD hDne hDcon] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨i, hi⟩ := hcover x hx
    have hti : t ∈ rangeInterval f (C i) := by
      rw [← hlevel x hx]
      exact mem_rangeInterval (hf.mono (hCS i)) (hC i) hi
    have hwi : w x ∈ rangeInterval w (C i) := mem_rangeInterval (hw.mono (hCS i)) (hC i) hi
    calc
      1 = (rangeInterval w (C i)).indicator (fun _ : ℝ => weights i) (w x) := by
        simp [Set.indicator_of_mem hwi, weights, hti]
      _ ≤ ∑ j, (rangeInterval w (C j)).indicator (fun _ : ℝ => weights j) (w x) :=
        Finset.single_le_sum (f := fun j => (rangeInterval w (C j)).indicator
          (fun _ : ℝ => weights j) (w x)) (fun j _ => Set.indicator_nonneg
          (fun _ _ => hweights j) (w x)) (Finset.mem_univ i)
  have h := weighted_interval_cover
    (fun i => sInf (w '' C i)) (fun i => sSup (w '' C i)) weights
    (sInf (w '' D)) (sSup (w '' D)) 1
    (sub_nonneg.mp (oscillation_nonneg (hw.mono hDS) hD hDne))
    (fun i => sub_nonneg.mp (oscillation_nonneg (hw.mono (hCS i)) (hC i) (hne i)))
    hweights hrange
  simp only [one_mul] at h
  change oscillation w D ≤ _ at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : t ∈ rangeInterval f (C i)
  · simp [weights, ht, CannonCrossEnergy.oscillation]
  · simp [weights, ht]
theorem finite_cell_level_comparison {ι : Type*} [Fintype ι]
    (C : ι → Set X) (hC : ∀ i, IsCompact (C i))
    (hne : ∀ i, (C i).Nonempty) (K : Set X)
    (hcover : ∀ x ∈ K, ∃ i, x ∈ C i)
    (f w : X → ℝ) (S : Set X) (hKS : K ⊆ S) (hCS : ∀ i, C i ⊆ S)
    (hf : ContinuousOn f S) (hw : ContinuousOn w S)
    (a b b₀ : ℝ) (hab : a ≤ b)
    (hlevels : ∀ t ∈ Icc a b, ∃ D : Set X,
      IsCompact D ∧ D.Nonempty ∧ IsPreconnected D ∧ D ⊆ K ∧
      (∀ x ∈ D, f x = t) ∧ b₀ ≤ oscillation w D) :
    b₀ * (b - a) ≤ ∑ i, oscillation f (C i) * oscillation w (C i) := by
  have hpoint : ∀ t ∈ Icc a b,
      b₀ ≤ ∑ i, (rangeInterval f (C i)).indicator
        (fun _ : ℝ => oscillation w (C i)) t := by
    intro t ht
    obtain ⟨D, hD, hDne, hDcon, hDK, hlevel, hwD⟩ := hlevels t ht
    exact hwD.trans (level_continuum_cover C hC hne f w S hCS hf hw D (hDK.trans hKS) hD hDne hDcon
      (fun x hx => hcover x (hDK hx)) t hlevel)
  have h := weighted_interval_cover
    (fun i => sInf (f '' C i)) (fun i => sSup (f '' C i))
    (fun i => oscillation w (C i)) a b b₀ hab
    (fun i => sub_nonneg.mp (oscillation_nonneg (hf.mono (hCS i)) (hC i) (hne i)))
    (fun i => oscillation_nonneg (hw.mono (hCS i)) (hC i) (hne i)) hpoint
  simpa only [CannonCrossEnergy.oscillation, mul_comm] using h
end CannonCrossEnergyLocal
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.OscillationPairwise ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Metric Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
namespace CannonScalarEnergy
open CannonCrossEnergy CannonPacking
lemma oscillation_le_of_pairwise {Y : Type*} [TopologicalSpace Y]
    {f : Y → ℝ} (hf : Continuous f) {A : Set Y} (hA : IsCompact A)
    {E : ℝ} (hE : 0 ≤ E) (hpair : ∀ x ∈ A, ∀ y ∈ A, |f x-f y| ≤ E) :
    oscillation f A ≤ E := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa [CannonCrossEnergy.oscillation] using hE
  obtain ⟨x,hx,heqx⟩ := (hA.image hf).sSup_mem (hne.image f)
  obtain ⟨y,hy,heqy⟩ := (hA.image hf).sInf_mem (hne.image f)
  have hh := (le_abs_self (f x-f y)).trans (hpair x hx y hy)
  simpa only [CannonCrossEnergy.oscillation,← heqx,← heqy] using hh
lemma oscillation_nonneg_of_compact {Y : Type*} [TopologicalSpace Y]
    {f : Y → ℝ} (hf : Continuous f) {A : Set Y} (hA : IsCompact A) :
    0 ≤ oscillation f A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [CannonCrossEnergy.oscillation]
  · exact oscillation_nonneg hf hA hne
theorem uniform_local_energy_bound {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    (Q : ℕ) (C A b : ℝ) (hp : PolynomialPacking (X := X) Q C)
    (hC : 0 ≤ C) (hA : 0 < A) (hb : 0 < b) :
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ {α β : Type*} [Fintype α] [Fintype β]
        (centers : α → X) (q : β → X) (r : ℝ),
        0 < r → max A (max 1 b)*r ≤ 1 →
        (∀ i j, i ≠ j → b*r ≤ dist (centers i) (centers j)) →
        (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
        ∀ (f : Y → ℝ), Continuous f → ∀ (cells : α → Set Y),
        (∀ i, IsCompact (cells i)) → ∀ (ρ : β → ℝ), (∀ j, 0 ≤ ρ j) →
        (∀ i, ∀ x ∈ cells i, ∀ y ∈ cells i, |f x-f y| ≤
          ∑ j ∈ Finset.univ.filter (fun j => dist (q j) (centers i) ≤ A*r), ρ j) →
        (∑ i, (oscillation f (cells i))^2) ≤ E*(∑ j, (ρ j)^2) := by
  classical
  obtain ⟨Bq,hBq⟩ := exists_overlap_bound Q C A 1 hp hC hA zero_lt_one
  obtain ⟨Bp,hBp⟩ := exists_overlap_bound Q C A b hp hC hA hb
  refine ⟨(Bq:ℝ)*Bp,by positivity,?_⟩
  intro α β _ _ centers q r hr hscale hc hq f hf cells hcells ρ hρ hlocal
  let R : α → Finset β := fun i => Finset.univ.filter
    (fun j => dist (q j) (centers i) ≤ A*r)
  have hscaleq : max A 1*r ≤ 1 := (mul_le_mul_of_nonneg_right
    (max_le_max_left A (le_max_left 1 b)) hr.le).trans hscale
  have hscalep : max A b*r ≤ 1 := (mul_le_mul_of_nonneg_right
    (max_le_max_left A (le_max_right 1 b)) hr.le).trans hscale
  have hrow : ∀ i, (R i).card ≤ Bq := by
    intro i
    simpa only [R,dist_comm] using hBq q Finset.univ (centers i) r hr hscaleq
      (fun i _ j _ hij => by simpa using hq i j hij)
  have hcol : ∀ j, (Finset.univ.filter (fun i => j ∈ R i)).card ≤ Bp := by
    intro j
    simpa only [R,Finset.mem_filter,Finset.mem_univ,true_and] using
      hBp centers Finset.univ (q j) r hr hscalep (fun i _ j _ hij => hc i j hij)
  calc
    (∑ i, (oscillation f (cells i))^2) ≤ ∑ i, (∑ j ∈ R i, ρ j)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (oscillation_nonneg_of_compact hf (hcells i))
        (oscillation_le_of_pairwise hf (hcells i)
          (Finset.sum_nonneg (fun j _ => hρ j)) (hlocal i)) 2
    _ ≤ (Bq:ℝ)*Bp*(∑ j, (ρ j)^2) :=
      CannonTransfer.overlap_energy R ρ Bq Bp hrow hcol
end CannonScalarEnergy
namespace CannonApprox
open CannonGrid CannonLevel CannonPacking CannonScalarEnergy CannonCrossEnergy CannonCells
theorem exists_scalar_energy_constant {X : Type*} [MetricSpace X]
    (Q : ℕ) (C L J b : ℝ) (hp : PolynomialPacking (X := X) Q C)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hJ : 0 < J) (hb : 0 < b)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (e : CannonGrid.Square → X), Topology.IsEmbedding e →
      ∀ {α β : Type*} [Fintype α] [Fintype β]
        (centers : α → X) (q : β → X) (r : ℝ),
        0 < r → max (L*(L*J+1)+3) (max 1 b)*r ≤ 1 →
        (∀ i j, i ≠ j → b*r ≤ dist (centers i) (centers j)) →
        (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
        (∀ i, Metric.ball (centers i) (L*(L*J+1)*r) ⊆ range e) →
        ∀ (ρ : β → ℝ), (∀ i, 0 ≤ ρ i) →
        Admissible (fun i => e ⁻¹' Metric.ball (q i) (2*r)) ρ →
        ∀ (n : ℕ) (hn : 0 < n),
        (∀ z : CannonGrid.Square, ∀ i : Index (3*n), weight (3*n) z i ≠ 0 →
          dist (e z) (e (vertex (3*n) (by omega) i)) < r) →
        (∑ i, (CannonCrossEnergy.oscillation
          (scalar (fun j => e ⁻¹' Metric.ball (q j) (2*r)) ρ n hn)
          (e ⁻¹' Metric.closedBall (centers i) (J*r)))^2) ≤ E*(∑ j, (ρ j)^2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 < L*(L*J+1)+3 := by positivity
  obtain ⟨E,hE,hbound⟩ := uniform_local_energy_bound (Y := CannonGrid.Square)
    Q C (L*(L*J+1)+3) b hp hC hA hb
  refine ⟨E,hE,?_⟩
  intro e he α β _ _ centers q r hr hscale hcenters hq hchart ρ hρ hadm n hn hmesh
  have hf := (scalar_properties _ ρ hρ hadm n hn).1
  apply hbound centers q r hr hscale hcenters hq _ hf
    (fun i => e ⁻¹' Metric.closedBall (centers i) (J*r))
    (fun i => (isClosed_closedBall.preimage he.continuous).isCompact) ρ hρ
  intro i x hx y hy
  exact scalar_local_oscillation e he L J r hL hJ hr hpaths (centers i) (hchart i)
    q ρ hρ hadm n hn hmesh x y (by simpa [dist_comm] using hx)
      (by simpa [dist_comm] using hy)
theorem exists_scalar_of_crossing_modulus {X : Type*} [MetricSpace X]
    (Q : ℕ) (C L J b : ℝ) (hp : PolynomialPacking (X := X) Q C)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hJ : 0 < J) (hb : 0 < b)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (e : CannonGrid.Square → X), Topology.IsEmbedding e →
      ∀ {β : Type*} [Fintype β] (q : β → X) (r : ℝ),
        0 < r → max (L*(L*J+1)+3) (max 1 b)*r ≤ 1 →
        (∀ i j, i ≠ j → r ≤ dist (q i) (q j)) →
        (∀ z : CannonGrid.Square, ∃ i, e z ∈ Metric.ball (q i) (2*r)) →
        ∃ f : CannonGrid.Square → ℝ,
          Continuous f ∧ (∀ z, f z ∈ Icc 0 1) ∧
          (∀ z ∈ topBand, f z = 0) ∧ (∀ z ∈ bottomBand, f z = 1) ∧
          (∀ t ∈ Ioo (0:ℝ) 1, ∃ A : Set CannonGrid.Square,
            IsCompact A ∧ IsConnected A ∧ A ⊆ centralRectangle ∧
            (∀ z ∈ A, f z = t) ∧ (∃ z ∈ A, z.1 = 0) ∧ (∃ z ∈ A, z.1 = 1) ∧
            (∀ {x y : CannonGrid.Square} (p : Path x y), f x < t →
              t < f y → ∃ s, p s ∈ A)) ∧
          (∀ {α : Type*} [Fintype α] (centers : α → X),
            (∀ i j, i ≠ j → b*r ≤ dist (centers i) (centers j)) →
            (∀ i, Metric.ball (centers i) (L*(L*J+1)*r) ⊆ range e) →
            (∑ i, (CannonCrossEnergy.oscillation f
                (e ⁻¹' Metric.closedBall (centers i) (J*r)))^2) ≤
              E*(modulus (fun j => e ⁻¹' Metric.ball (q j) (2*r)) CannonRectangle.leftRight)⁻¹) := by
  obtain ⟨E,hE,henergy⟩ := exists_scalar_energy_constant Q C L J b hp hC hL hJ hb hpaths
  refine ⟨E,hE,?_⟩
  intro e he β _ q r hr hscale hq hcover
  obtain ⟨_,ρ,hρ,hadm,hdual⟩ := CannonRectangle.exists_dual_weights
    (fun i => e ⁻¹' Metric.ball (q i) (2*r)) hcover
  obtain ⟨n,hn,hmesh⟩ := exists_mesh e he.continuous hr
  have hf := scalar_properties _ ρ hρ hadm n hn
  refine ⟨scalar _ ρ n hn,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2,?_,?_⟩
  · intro t ht
    exact scalar_level _ ρ hρ hadm n hn ht
  · intro α _ centers hsep hchart
    rw [← hdual]
    exact henergy e he centers q r hr hscale hsep hq hchart ρ hρ hadm n hn hmesh
end CannonApprox
open Set Metric Topology
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.ScalarAnnularConstant ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open Set Filter Topology
open Set MeasureTheory
open scoped BigOperators
open Set unitInterval
namespace CannonApprox
open CannonGrid CannonChart CannonPacking CannonCrossEnergy CannonScalarEnergy CannonAnnular Metric
theorem exists_scalar_annular_constant {X : Type*} [MetricSpace X]
    [LocallyPathConnectedSpace X] (Q : ℕ) (CP C c L : ℝ)
    (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (hC : 0 ≤ C) (hc : 0 < c) (hL : 1 ≤ L)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (e : CannonGrid.Square → X), Topology.IsEmbedding e →
      ∀ (d₁ : ℝ), (∀ A : Set CannonGrid.Square, IsCompact A →
        (∃ x ∈ A, x.1 = 0) → (∃ x ∈ A, x.1 = 1) → d₁ ≤ diam (e '' A)) →
      ∀ {β γ : Type*} [Fintype β] [Fintype γ]
        (ξ : β → X) (p : γ → X) (h : X → X), Continuous h →
      ∀ (o : X) (R r d₀ s : ℝ),
      0 < R → R ≤ 1 → 4*R < d₁ → 0 < r → r ≤ R/2 →
      (L*(L*2+1)+3)*r ≤ R/4 →
      max (C+2) (max c 1)*(r/R) ≤ 1 →
      0 < s → L*s ≤ R/2 → Metric.ball o (4*R) ⊆ range e →
      (∀ i j, i ≠ j → r/R ≤ dist (ξ i) (ξ j)) →
      (∀ i j, i ≠ j → r ≤ dist (p i) (p j)) →
      (∀ y : X, ∃ j, dist (p j) y ≤ r) →
      (∀ u v, dist u o ≤ 3*R → dist v o ≤ 3*R →
        dist (h u) (h v) ≤ C/R * dist u v) →
      (∀ u v, dist u o ≤ 3*R → dist v o ≤ 3*R →
        c/R * dist u v ≤ dist (h u) (h v)) →
      (∀ u v, dist u o ≤ 2*R → dist v o ≤ 2*R →
        R ≤ dist u v → d₀ ≤ dist (h u) (h v)) →
      ∀ (ω : β → ℝ), MacroscopicAdmissible ξ (r/R) d₀ ω →
      ∀ (ρ : γ → ℝ), (∀ j, 0 ≤ ρ j) →
      Admissible (fun j => e ⁻¹' Metric.ball (p j) (2*r)) ρ →
      ∀ (n : ℕ) (hn : 0 < n),
      (∀ z : CannonGrid.Square, ∀ i : Index (3*n), weight (3*n) z i ≠ 0 →
        dist (e z) (e (vertex (3*n) (by omega) i)) < r) →
      ∀ a b : CannonGrid.Square, dist o (e a) ≤ s → dist o (e b) ≤ s →
      let f := scalar (fun j => e ⁻¹' Metric.ball (p j) (2*r)) ρ n hn
      (f b-f a)^2 ≤ E*(∑ j, (ω j)^2)*
        (∑ j ∈ Finset.univ.filter
          (fun j => R/4 ≤ dist (p j) o ∧ dist (p j) o ≤ 4*R), (ρ j)^2) := by
  classical
  let A := L*(L*2+1)+3
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 < A := by dsimp [A]; positivity
  have hAone : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg L]
  obtain ⟨E,hE,hbound⟩ := exists_packed_annular_constant Q CP C c A hpack hCP hC hc hA
  refine ⟨E,hE,?_⟩
  intro e he d₁ hd₁ β γ _ _ ξ p h hh o R r d₀ s hR hRone hdR hr hrR hAr
    hscaleT hs hsR hchart hξsep hpsep hpnet hzoom hlow hlarge ω hω ρ hρ hadm n hn hmesh a b ha hb
  let Cells := fun j => e ⁻¹' Metric.ball (p j) (2*r)
  let f := scalar Cells ρ n hn
  have hf := (scalar_properties Cells ρ hρ hadm n hn).1
  have hfI := (scalar_properties Cells ρ hρ hadm n hn).2.1
  let α := {j : γ // R/2 ≤ dist (p j) o ∧ dist (p j) o ≤ 3*R}
  let q : α → X := fun i => p i.val
  have hq (i : α) : R/2 ≤ dist (q i) o ∧ dist (q i) o ≤ 3*R := i.property
  have hqsep (i j : α) (hne : i ≠ j) : r ≤ dist (q i) (q j) :=
    hpsep i.val j.val (fun heq => hne (Subtype.ext heq))
  have hnet (y : X) (hy : R ≤ dist y o) (hy' : dist y o ≤ 2*R) :
      ∃ i : α, dist (q i) y ≤ r := by
    obtain ⟨j,hj⟩ := hpnet y
    have ht₁ := dist_triangle y (p j) o
    have ht₂ := dist_triangle (p j) y o
    rw [dist_comm y (p j)] at ht₁
    have hmem : R/2 ≤ dist (p j) o ∧ dist (p j) o ≤ 3*R := by constructor <;> linarith
    exact ⟨⟨j,hmem⟩,hj⟩
  have hchartq (i : α) : Metric.ball (q i) (L*(L*2+1)*r) ⊆ range e := by
    intro y hy
    apply hchart
    change dist y o < 4*R
    have ht := dist_triangle y (q i) o
    have hhq := (hq i).2
    change dist y (q i) < L*(L*2+1)*r at hy
    change A*r ≤ R/4 at hAr
    dsimp [A] at hAr
    nlinarith
  have hinner : 2 < L*(L*2+1) := by nlinarith [sq_nonneg (L-1)]
  have hclosedq (i : α) : Metric.closedBall (q i) (2*r) ⊆ range e := by
    intro y hy
    apply hchartq i
    change dist y (q i) < L*(L*2+1)*r
    exact (show dist y (q i) ≤ 2*r from hy).trans_lt (mul_lt_mul_of_pos_right hinner hr)
  let K (i : α) := e ⁻¹' Metric.closedBall (q i) (2*r)
  have hK (i : α) : IsCompact (K i) := (isClosed_closedBall.preimage he.continuous).isCompact
  have hKn (i : α) : (K i).Nonempty := by
    obtain ⟨x,hx⟩ := hclosedq i (Metric.mem_closedBall_self (by positivity : 0 ≤ 2*r))
    refine ⟨x,?_⟩
    change e x ∈ Metric.closedBall (q i) (2*r)
    rw [hx]
    exact Metric.mem_closedBall_self (by positivity)
  let lo := fun i => sInf (f '' K i)
  let hi := fun i => sSup (f '' K i)
  have hlu (i : α) : lo i ≤ hi i :=
    csInf_le_csSup ((hKn i).image f) ((hK i).image hf).bddBelow ((hK i).image hf).bddAbove
  have hrange (i : α) (z : X) (hz : dist z (q i) ≤ 2*r) :
      extend e f z ∈ Icc (lo i) (hi i) := by
    obtain ⟨x,rfl⟩ := hclosedq i hz
    rw [extend_apply e he.injective]
    exact mem_rangeInterval hf (hK i) hz
  have hlocal (i : α) : hi i-lo i ≤ ∑ j ∈ Finset.univ.filter
      (fun j => dist (p j) (q i) ≤ A*r), ρ j := by
    apply oscillation_le_of_pairwise hf (hK i)
      (Finset.sum_nonneg (fun j _ => hρ j))
    intro x hx y hy
    exact scalar_local_oscillation e he L 2 r hL (by norm_num) hr hpaths (q i)
      (hchartq i) p ρ hρ hadm n hn hmesh x y
      (by simpa only [K,mem_preimage,mem_closedBall,dist_comm] using hx)
      (by simpa only [K,mem_preimage,mem_closedBall,dist_comm] using hy)
  have hscaleS : max A 1*r ≤ 1 := by
    rw [max_eq_left hAone]
    exact hAr.trans ((div_le_self hR.le (by norm_num : (1:ℝ) ≤ 4)).trans hRone)
  have hordered (a b : CannonGrid.Square) (ha : dist o (e a) ≤ s) (hb : dist o (e b) ≤ s)
      (hab : f a ≤ f b) :
      (f b-f a)^2 ≤ E*(∑ j, (ω j)^2)*
        (∑ j ∈ Finset.univ.filter
          (fun j => R/4 ≤ dist (p j) o ∧ dist (p j) o ≤ 4*R), (ρ j)^2) := by
    obtain ⟨π,hπ⟩ := hpaths o (e a) (e b) s hs ha hb
    have hπr (v : unitInterval) : π v ∈ range e := by
      apply hchart
      change dist (π v) o < 4*R
      have hv := hπ v
      change dist o (π v) < L*s at hv
      rw [dist_comm] at hv
      linarith
    have hlev : ∀ t : ℝ, ∃ S : Set X, t ∈ Ioo (f a) (f b) →
        IsPreconnected S ∧ 4*R < diam S ∧ (∃ z ∈ S, dist z o ≤ R/2) ∧
        ∀ z ∈ S, extend e f z = t := by
      intro t
      by_cases ht : t ∈ Ioo (f a) (f b)
      · have ht01 : t ∈ Ioo (0:ℝ) 1 :=
          ⟨(hfI a).1.trans_lt ht.1,ht.2.trans_le (hfI b).2⟩
        obtain ⟨S,hS,hcon,_,hd,hval,hhit⟩ :=
          scalar_ambient_level e he Cells ρ hρ hadm n hn d₁ hd₁ t ht01
        obtain ⟨v,hv⟩ := hhit π hπr ht.1 ht.2
        refine ⟨S,fun _ => ⟨hcon.isPreconnected,hdR.trans_le hd,⟨π v,hv,?_⟩,hval⟩⟩
        have hpv := hπ v
        change dist o (π v) < L*s at hpv
        simpa only [dist_comm] using hpv.le.trans hsR
      · exact ⟨∅,fun htt => (ht htt).elim⟩
    choose Clevel hlevel using hlev
    exact hbound q ξ p h hh (extend e f) lo hi o R r d₀ (f a) (f b)
      hR hr hrR hAr hscaleT hscaleS hab hlu hq hqsep hξsep hpsep hnet hzoom hlow
      hlarge hrange ω hω ρ hρ hlocal Clevel hlevel
  rcases le_total (f a) (f b) with hab | hab
  · exact hordered a b ha hb hab
  · change (f b-f a)^2 ≤ _
    have hsquare : (f b-f a)^2 = (f a-f b)^2 := by ring
    rw [hsquare]
    exact hordered b a hb ha hab
end CannonApprox
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.IndicesPreimageImage ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
open Set Topology unitInterval
namespace CannonCells
open CannonDuality
variable {X Y ι : Type*} [Fintype ι]
lemma indices_preimage_image (e : X → Y) (C : ι → Set Y) (A : Set X) :
    indices (fun i => e ⁻¹' C i) A = indices C (e '' A) := by
  ext i
  rw [mem_indices,mem_indices]
  constructor
  · rintro ⟨x,hx,hc⟩
    exact ⟨e x,⟨x,hx,rfl⟩,hc⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,hc⟩
    exact ⟨x,hx,hc⟩
lemma incidence_preimage_image (e : X → Y) (C : ι → Set Y) (A : Set X) :
    incidence (fun i => e ⁻¹' C i) A = incidence C (e '' A) := by
  unfold incidence
  rw [indices_preimage_image]
lemma familyVectors_preimage_image (e : X → Y) (C : ι → Set Y) (F : Set (Set X)) :
    familyVectors (fun i => e ⁻¹' C i) F =
      familyVectors C {B | ∃ A ∈ F, B = e '' A} := by
  ext v
  rw [mem_familyVectors,mem_familyVectors]
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨e '' A,⟨A,hA,rfl⟩,(incidence_preimage_image e C A).symm⟩
  · rintro ⟨B,⟨A,hA,rfl⟩,rfl⟩
    exact ⟨A,hA,incidence_preimage_image e C A⟩
lemma modulus_preimage_image (e : X → Y) (C : ι → Set Y) (F : Set (Set X)) :
    modulus (fun i => e ⁻¹' C i) F = modulus C {B | ∃ A ∈ F, B = e '' A} := by
  unfold modulus
  rw [familyVectors_preimage_image]
end CannonCells
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.NormalizedModulus ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
open Set Topology unitInterval
namespace CannonCharts
open CannonCells
theorem normalized_modulus {X ι : Type*} [Fintype ι]
    (e : Plane → X) (C : ι → Set X) :
    modulus (fun i => (e ∘ squareMap) ⁻¹' C i) CannonRectangle.leftRight =
      modulus C (stripFamily e) := by
  rw [modulus_preimage_image,stripFamily_eq_image]
end CannonCharts
namespace CannonApprox
open CannonCharts CannonRectangle CannonCells
theorem localized_reciprocal_weights {X : Type*} [MetricSpace X] [CompactSpace X]
    (φ : X ≃ₜ CannonCharts.SphereTwo) (d : ℝ) (hd : 0 < d)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (C : (n : ℕ) → ι n → Set X) (hC : ∀ n x, ∃ i, x ∈ C n i)
    (hM : ∀ n, 0 < modulus (C n) (largeFamily (X := X) d)) :
    ∃ E : CannonGrid.Square → X, Topology.IsEmbedding E ∧
      ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ → ℕ, StrictMono N ∧
        ∃ ρ : (n : ℕ) → ι (N n) → ℝ, ∀ n,
          (∀ i, 0 ≤ ρ n i) ∧ Admissible (fun i => E ⁻¹' C (N n) i) (ρ n) ∧
          (∑ i, (ρ n i)^2) ≤ A / modulus (C (N n)) (largeFamily d) := by
  obtain ⟨e,he,_,c,hc,N,hN,hlocal⟩ := rectangle_modulus_localization φ d hd ι C hC
  let E : CannonGrid.Square → X := e ∘ squareMap
  have hE : Topology.IsEmbedding E := he.isEmbedding.comp squareMap_embedding
  have hweights (n : ℕ) := CannonRectangle.exists_dual_weights
    (fun i => E ⁻¹' C (N n) i) (fun z => hC (N n) (E z))
  choose ρ hρ hadm heq using fun n => (hweights n).2
  refine ⟨E,hE,c⁻¹,inv_pos.mpr hc,N,hN,ρ,?_⟩
  intro n
  refine ⟨hρ n,hadm n,?_⟩
  rw [heq]
  have hloc : c*modulus (C (N n)) (largeFamily d) ≤
      modulus (fun i => E ⁻¹' C (N n) i) leftRight := by
    simpa only [E,normalized_modulus] using hlocal n
  calc
    (modulus (fun i => E ⁻¹' C (N n) i) leftRight)⁻¹ ≤
        (c*modulus (C (N n)) (largeFamily d))⁻¹ :=
      inv_anti₀ (mul_pos hc (hM (N n))) hloc
    _ = c⁻¹ / modulus (C (N n)) (largeFamily d) := by rw [mul_inv,div_eq_mul_inv]
theorem localized_chart_reciprocal_weights {X : Type*} [MetricSpace X] [CompactSpace X]
    (φ : X ≃ₜ CannonCharts.SphereTwo) (d : ℝ) (hd : 0 < d)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (C : (n : ℕ) → ι n → Set X) (hC : ∀ n x, ∃ i, x ∈ C n i)
    (hM : ∀ n, 0 < modulus (C n) (largeFamily (X := X) d)) :
    ∃ e : Plane → X, Topology.IsOpenEmbedding e ∧
      ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ → ℕ, StrictMono N ∧
        ∃ ρ : (n : ℕ) → ι (N n) → ℝ, ∀ n,
          (∀ i, 0 ≤ ρ n i) ∧
          Admissible (fun i => (e ∘ squareMap) ⁻¹' C (N n) i) (ρ n) ∧
          (∑ i, (ρ n i)^2) ≤ A / modulus (C (N n)) (largeFamily d) := by
  obtain ⟨e,he,_,c,hc,N,hN,hlocal⟩ := rectangle_modulus_localization φ d hd ι C hC
  let E : CannonGrid.Square → X := e ∘ squareMap
  have hweights (n : ℕ) := CannonRectangle.exists_dual_weights
    (fun i => E ⁻¹' C (N n) i) (fun z => hC (N n) (E z))
  choose ρ hρ hadm heq using fun n => (hweights n).2
  refine ⟨e,he,c⁻¹,inv_pos.mpr hc,N,hN,ρ,?_⟩
  intro n
  refine ⟨hρ n,hadm n,?_⟩
  rw [heq]
  have hloc : c*modulus (C (N n)) (largeFamily d) ≤
      modulus (fun i => E ⁻¹' C (N n) i) leftRight := by
    simpa only [E,normalized_modulus] using hlocal n
  calc
    (modulus (fun i => E ⁻¹' C (N n) i) leftRight)⁻¹ ≤
        (c*modulus (C (N n)) (largeFamily d))⁻¹ :=
      inv_anti₀ (mul_pos hc (hM (N n))) hloc
    _ = c⁻¹ / modulus (C (N n)) (largeFamily d) := by rw [mul_inv,div_eq_mul_inv]
end CannonApprox
open Set Filter Topology
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.LaterRecord ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set unitInterval
open Set Metric Topology
open Set Topology unitInterval
open Set Filter Topology
namespace CannonRecords
lemma exists_later_record (f : ℕ → ℝ) (hunbounded : ∀ C : ℝ, ∃ n, C < f n)
    (n : ℕ) (C : ℝ) :
    ∃ k, n < k ∧ C < f k ∧ ∀ l ≤ k, f l ≤ f k := by
  obtain ⟨a,ha,hmax⟩ := (Finset.range (n+1)).exists_max_image f (by simp)
  obtain ⟨m,hm⟩ := hunbounded (max C (f a))
  obtain ⟨k,hk,hkmax⟩ := (Finset.range (m+1)).exists_max_image f (by simp)
  have hmk : f m ≤ f k := hkmax m (by simp)
  have hnk : n < k := by
    by_contra hn
    have hk' : k ≤ n := le_of_not_gt hn
    have hak := hmax k (by simpa using hk')
    have hma : f a < f m := (le_max_right C (f a)).trans_lt hm
    linarith
  refine ⟨k,hnk,(le_max_left C (f a)).trans_lt (hm.trans_le hmk),?_⟩
  intro l hl
  apply hkmax l
  exact Finset.mem_range.mpr (lt_of_le_of_lt hl (Finset.mem_range.mp hk))
theorem exists_records (f : ℕ → ℝ) (hunbounded : ∀ C : ℝ, ∃ n, C < f n) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (f ∘ N) atTop atTop ∧
      ∀ j l, l ≤ N j → f l ≤ f (N j) := by
  choose next hnext using exists_later_record f hunbounded
  let N : ℕ → ℕ := fun j => Nat.rec (next 0 0) (fun i n => next n (i+1)) j
  have hzero : N 0 = next 0 0 := rfl
  have hsucc (i : ℕ) : N (i+1) = next (N i) (i+1) := rfl
  have hstrict : StrictMono N := strictMono_nat_of_lt_succ (fun i => by
    rw [hsucc]
    exact (hnext (N i) (i+1)).1)
  refine ⟨N,hstrict,?_,?_⟩
  · apply tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ))
    · intro j
      cases j with
      | zero => simpa only [Function.comp_apply, hzero, Nat.cast_zero] using (hnext 0 0).2.1.le
      | succ j => simpa only [Function.comp_apply, hsucc, Nat.cast_add, Nat.cast_one] using
            (hnext (N j) (j+1)).2.1.le
    · exact tendsto_natCast_atTop_atTop
  · intro j l hl
    cases j with
    | zero => exact (hnext 0 0).2.2 l hl
    | succ j => exact (hnext (N j) (j+1)).2.2 l hl
theorem weighted_records (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n)
    (lam : ℝ) (hlam : 1 ≤ lam) (hunbounded : ∀ C : ℝ, ∃ n, C < M n / lam^n) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (M ∘ N) atTop atTop ∧
      ∀ j l, l ≤ N j → M (N j-l) ≤ (lam^l)⁻¹ * M (N j) := by
  obtain ⟨N,hN,hlim,hrecord⟩ := exists_records (fun n => M n/lam^n) hunbounded
  have hlampos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  refine ⟨N,hN,?_,?_⟩
  · apply tendsto_atTop_mono (g := M ∘ N) (f := (fun n => M n/lam^n) ∘ N) _ hlim
    intro j
    exact div_le_self (hM _) (one_le_pow₀ hlam)
  · intro j l hl
    have hh := hrecord j (N j-l) (Nat.sub_le _ _)
    have hpow : lam^(N j) = lam^(N j-l)*lam^l := by
      rw [← pow_add, Nat.sub_add_cancel hl]
    rw [div_le_div_iff₀ (pow_pos hlampos _) (pow_pos hlampos _)] at hh
    rw [hpow] at hh
    have : M (N j-l)*lam^l ≤ M (N j) := by
      apply (mul_le_mul_iff_left₀ (pow_pos hlampos (N j-l))).mp
      nlinarith [hh]
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ (pow_pos hlampos l)).mpr this
end CannonRecords
namespace CannonApprox
open CannonCharts CannonCells CannonGrid CannonRecords Filter
theorem record_scalar_sequence {X : Type*} [MetricSpace X] [CompactSpace X]
    (φ : X ≃ₜ CannonCharts.SphereTwo) (d : ℝ) (hd : 0 < d)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hcover : ∀ n x, ∃ i, x ∈ Metric.ball (p n i) (2*r n))
    (hM : ∀ n, 0 < modulus (fun i => Metric.ball (p n i) (2*r n)) (largeFamily d))
    (lam : ℝ) (hlam : 1 ≤ lam)
    (hunbounded : ∀ A : ℝ, ∃ n,
      A < modulus (fun i => Metric.ball (p n i) (2*r n)) (largeFamily d)/lam^n) :
    let M := fun n => modulus (fun i => Metric.ball (p n i) (2*r n)) (largeFamily d)
    ∃ e : Plane → X, Topology.IsOpenEmbedding e ∧
      ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (M ∘ N) atTop atTop ∧
        (∀ j l, l ≤ N j → M (N j-l) ≤ (lam^l)⁻¹*M (N j)) ∧
        ∃ ρ : (j : ℕ) → ι (N j) → ℝ, ∃ m : ℕ → ℕ, ∃ hm : ∀ j, 0 < m j,
          ∀ j, (∀ i, 0 ≤ ρ j i) ∧
            Admissible (fun i => (e ∘ squareMap) ⁻¹' Metric.ball (p (N j) i) (2*r (N j))) (ρ j) ∧
            (∑ i, (ρ j i)^2) ≤ A/M (N j) ∧
            (∀ z : Square, ∀ i : Index (3*m j), weight (3*m j) z i ≠ 0 →
              dist ((e ∘ squareMap) z)
                ((e ∘ squareMap) (vertex (3*m j) (by have := hm j; omega) i)) < r (N j)) := by
  let C := fun n i => Metric.ball (p n i) (2*r n)
  let M := fun n => modulus (C n) (largeFamily d)
  obtain ⟨R,hR,hMR,hrec⟩ := weighted_records M (fun n => (hM n).le) lam hlam hunbounded
  obtain ⟨e,he,A,hA,S,hS,ρ,hρ⟩ := localized_chart_reciprocal_weights φ d hd
    (fun n => ι (R n)) (fun n => C (R n)) (fun n => hcover (R n)) (fun n => hM (R n))
  let N := R ∘ S
  have hE : Topology.IsEmbedding (e ∘ squareMap) := he.isEmbedding.comp squareMap_embedding
  have hmesh (j : ℕ) := exists_mesh (e ∘ squareMap) hE.continuous (hr (N j))
  choose m hm hmesh using hmesh
  refine ⟨e,he,A,hA,N,hR.comp hS,hMR.comp hS.tendsto_atTop,?_,ρ,m,hm,?_⟩
  · intro j l hl
    exact hrec (S j) l hl
  · intro j
    exact ⟨(hρ j).1,(hρ j).2.1,(hρ j).2.2,hmesh j⟩
end CannonApprox
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.Dirac ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open Set Filter Topology
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open scoped NNReal ENNReal
namespace CannonAtomic
open scoped Classical
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
public def dirac (p : X) : FiniteMeasure X := ⟨Measure.dirac p,inferInstance⟩
public def atomic (p : ι → X) (w : ι → ℝ) (M : ℝ) (_hM : 0 ≤ M) : FiniteMeasure X :=
  ∑ i, Real.toNNReal (M*(w i)^2) • dirac (p i)
lemma dirac_apply (p : X) (S : Set X) (hS : MeasurableSet S) :
    (dirac p S : ℝ) = if p ∈ S then 1 else 0 := by
  classical
  rw [dirac, FiniteMeasure.mk_apply]
  rw [Measure.dirac_apply' p hS]
  by_cases hp : p ∈ S <;> simp [hp]
lemma sum_apply {κ : Type*} (F : κ → FiniteMeasure X) (s : Finset κ) (S : Set X) :
    ((∑ i ∈ s, F i) S : ℝ) = ∑ i ∈ s, (F i S : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, FiniteMeasure.coeFn_add, Pi.add_apply,
      NNReal.coe_add, ih]
theorem atomic_apply (p : ι → X) (w : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (S : Set X) (hS : MeasurableSet S) :
    (atomic p w M hM S : ℝ) = M*(∑ i ∈ Finset.univ.filter (fun i => p i ∈ S), (w i)^2) := by
  classical
  rw [atomic, sum_apply]
  rw [Finset.mul_sum]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [FiniteMeasure.smul_apply]
  change ((Real.toNNReal (M*w i^2) * dirac (p i) S : NNReal) : ℝ) = _
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg hM (sq_nonneg _)),
    dirac_apply _ S hS]
  split_ifs <;> simp
lemma atomic_mass (p : ι → X) (w : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ((atomic p w M hM).mass : ℝ) = M*(∑ i, (w i)^2) := by
  simpa only [FiniteMeasure.mass, mem_univ, Finset.filter_true] using
    atomic_apply p w M hM univ MeasurableSet.univ
theorem mass_bound (p : ι → X) (w : ι → ℝ) (M : ℝ) (hM : 0 < M)
    (C : ℝ) (henergy : (∑ i, (w i)^2) ≤ C/M) :
    ((atomic p w M hM.le).mass : ℝ) ≤ C := by
  rw [atomic_mass]
  exact (mul_le_mul_of_nonneg_left henergy hM.le).trans_eq (by field_simp)
end CannonAtomic
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.ClosedAnnulus ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open Set Filter Topology
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open scoped NNReal ENNReal
namespace CannonAtomic
open Set MeasureTheory
open scoped Classical
theorem record_annular_bound {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (p : ι → X) (w : ι → ℝ) (M M' E D L : ℝ) (hM : 0 < M)
    (hE : 0 ≤ E) (_hL : 0 < L) (hrecord : M' ≤ M/L)
    (S : Set X) (hS : MeasurableSet S)
    (hbound : D^2 ≤ E*M'*(∑ i ∈ Finset.univ.filter (fun i => p i ∈ S), (w i)^2)) :
    D^2 ≤ (E/L)*(atomic p w M hM.le S : ℝ) := by
  classical
  rw [atomic_apply p w M hM.le S hS]
  have hs : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => p i ∈ S), (w i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc
    D^2 ≤ E*M'*(∑ i ∈ Finset.univ.filter (fun i => p i ∈ S), (w i)^2) := hbound
    _ ≤ E*(M/L)*(∑ i ∈ Finset.univ.filter (fun i => p i ∈ S), (w i)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrecord hE) hs
    _ = (E/L)*(M*(∑ i ∈ Finset.univ.filter (fun i => p i ∈ S), (w i)^2)) := by ring
end CannonAtomic
open Set Filter Metric Topology
namespace CannonAnnularCompactness
variable {X : Type*} [PseudoMetricSpace X]
public def closedAnnulus (x : X) (R : ℝ) : Set X :=
  {y | R/4 ≤ dist y x ∧ dist y x ≤ 4*R}
lemma annuli_disjoint (x : X) (R S : ℝ) (h : 16*S < R) :
    Disjoint (closedAnnulus x R) (closedAnnulus x S) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  dsimp [closedAnnulus] at hy hz
  linarith [hy.1, hz.2]
theorem disjoint_atomic_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → Finset ι) (w : ι → ℝ) (hA : Pairwise (fun i j => Disjoint (A i) (A j))) :
    (∑ k, ∑ i ∈ A k, (w i)^2) ≤ ∑ i, (w i)^2 := by
  classical
  rw [← Finset.sum_biUnion (fun _ _ _ _ hne => hA hne)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  exact fun i _ _ => sq_nonneg _
theorem many_annuli_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → Finset ι) (w : ι → ℝ) (hA : Pairwise (fun i j => Disjoint (A i) (A j)))
    (D C E : ℝ) (hC : 0 ≤ C) (hmass : (∑ i, (w i)^2) ≤ E)
    (hlocal : ∀ k, D^2 ≤ C * (∑ i ∈ A k, (w i)^2)) :
    (Fintype.card κ : ℝ)*D^2 ≤ C*E := by
  calc
    _ = ∑ k : κ, D^2 := by simp
    _ ≤ ∑ k : κ, C * (∑ i ∈ A k, (w i)^2) :=
      Finset.sum_le_sum (fun k _ => hlocal k)
    _ = C * (∑ k : κ, ∑ i ∈ A k, (w i)^2) := (Finset.mul_sum ..).symm
    _ ≤ C * (∑ i, (w i)^2) :=
      mul_le_mul_of_nonneg_left (disjoint_atomic_energy A w hA) hC
    _ ≤ C*E := mul_le_mul_of_nonneg_left hmass hC
theorem equicontinuousAt_of_tail_quadratic (f : ℕ → X → ℝ) (x : X) (E : ℝ)
    (hE : 0 ≤ E) (hf : ∀ n, ContinuousAt (f n) x)
    (hb : ∀ m : ℕ, ∃ δ > 0, ∃ N : ℕ,
      ∀ n, N ≤ n → ∀ y, dist y x < δ →
        (m : ℝ)*(f n x-f n y)^2 ≤ E) :
    EquicontinuousAt f x := by
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (E/ε^2)
  have hmpos : (0:ℝ) < m := (div_nonneg hE (sq_nonneg ε)).trans_lt hm
  have hsmall : E < (m:ℝ)*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hm
  obtain ⟨δ, hδ, N, hN⟩ := hb m
  have heq : EquicontinuousAt (fun n : Fin N => f n) x :=
    equicontinuousAt_finite.mpr (fun n => hf n)
  have hfin := Metric.equicontinuousAt_iff_right.mp heq ε hε
  filter_upwards [hfin, Metric.ball_mem_nhds x hδ] with y hy hyr n
  by_cases hn : n < N
  · exact hy ⟨n, hn⟩
  · have hbound := hN n (le_of_not_gt hn) y hyr
    rw [Real.dist_eq]
    by_contra hh
    have hge : ε ≤ |f n x-f n y| := le_of_not_gt hh
    have hsq := pow_le_pow_left₀ hε.le hge 2
    rw [sq_abs] at hsq
    have := mul_le_mul_of_nonneg_left hsq hmpos.le
    linarith
end CannonAnnularCompactness
namespace CannonAnnularCompactness
open MeasureTheory
open scoped NNReal ENNReal
lemma finite_measure_disjoint_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : FiniteMeasure X) (A : ι → Set X) (hmeas : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    (∑ i, (μ (A i) : ℝ)) ≤ (μ.mass : ℝ) := by
  classical
  have h := sum_measure_le_measure_univ (μ := (μ : Measure X))
    (s := Finset.univ) (t := A) (fun i _ => (hmeas i).nullMeasurableSet)
    (fun i _ j _ hij => (hdis hij).aedisjoint)
  simp only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h
  have h' : (∑ i, μ (A i) : ℝ≥0) ≤ μ univ := by exact_mod_cast h
  exact_mod_cast h'
theorem equicontinuousAt_of_disjoint_measures {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace Y]
    (f : ℕ → X → ℝ) (x : X) (μ : ℕ → FiniteMeasure Y) (C E : ℝ)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hmass : ∀ n, ((μ n).mass : ℝ) ≤ E)
    (hf : ∀ n, ContinuousAt (f n) x)
    (hb : ∀ m : ℕ, ∃ A : Fin (m+1) → Set Y,
      (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, ∃ δ > 0, ∃ N : ℕ, ∀ n, N ≤ n → ∀ y, dist y x < δ →
        (f n x - f n y)^2 ≤ C*(μ n (A i) : ℝ)) :
    EquicontinuousAt f x := by
  classical
  apply equicontinuousAt_of_tail_quadratic f x (C*E) (mul_nonneg hC hE) hf
  intro m
  obtain ⟨A,hA,hdis,hb⟩ := hb m
  choose δ hδ N hN using hb
  let d := Finset.univ.inf' Finset.univ_nonempty δ
  have hd : 0 < d := (Finset.lt_inf'_iff _).mpr (fun i _ => hδ i)
  let n₀ := Finset.univ.sup N
  refine ⟨d,hd,n₀,?_⟩
  intro n hn y hy
  have hlocal (i : Fin (m+1)) : (f n x-f n y)^2 ≤ C*(μ n (A i) : ℝ) := by
    apply hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn) y
    exact hy.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
  have he : ((m+1 : ℕ) : ℝ)*(f n x-f n y)^2 ≤ C*E := by
    calc
      _ = ∑ i : Fin (m+1), (f n x-f n y)^2 := by simp
      _ ≤ ∑ i : Fin (m+1), C*(μ n (A i) : ℝ) := Finset.sum_le_sum (fun i _ => hlocal i)
      _ = C*(∑ i : Fin (m+1), (μ n (A i) : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ C*((μ n).mass : ℝ) := mul_le_mul_of_nonneg_left
        (finite_measure_disjoint_sum (μ n) A hA hdis) hC
      _ ≤ C*E := mul_le_mul_of_nonneg_left (hmass n) hC
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m)
    (sq_nonneg (f n x-f n y))).trans he
theorem equicontinuousAt_of_annular_tails {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (f : ℕ → X → ℝ) (x : X) (μ : ℕ → FiniteMeasure X) (C E : ℝ)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hmass : ∀ n, ((μ n).mass : ℝ) ≤ E)
    (hf : ∀ n, ContinuousAt (f n) x)
    (R : ℕ → ℝ) (hR : ∀ i j, i < j → 16*R j < R i)
    (hb : ∀ i, ∃ δ > 0, ∃ N : ℕ, ∀ n, N ≤ n → ∀ y, dist y x < δ →
      (f n x - f n y)^2 ≤ C*(μ n (closedAnnulus x (R i)) : ℝ)) :
    EquicontinuousAt f x := by
  apply equicontinuousAt_of_disjoint_measures f x μ C E hC hE hmass hf
  intro m
  refine ⟨fun i => closedAnnulus x (R i), ?_, ?_, fun i => hb i⟩
  · intro i
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact annuli_disjoint x (R i) (R j) (hR i j h)
    · exact (annuli_disjoint x (R j) (R i) (hR j i h)).symm
end CannonAnnularCompactness
open Set Filter Topology
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.Osc ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open scoped NNReal ENNReal
open Set Filter Metric Topology
open Set Filter Topology
namespace CannonScales
lemma inverse_geometric_tendsto_zero {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ => (a^n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ha)
lemma inverse_geometric_antitone {a : ℝ} (ha : 1 < a) :
    Antitone (fun n : ℕ => (a^n)⁻¹) := by
  intro i j hij
  exact inv_le_inv₀ (by positivity) (by positivity) |>.mpr
    (pow_le_pow_right₀ ha.le hij)
theorem exists_spaced_geometric {a : ℝ} (ha : 1 < a) (l₀ : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ i j : ℕ, i < j →
      16*(a^(l₀+b*j))⁻¹ < (a^(l₀+b*i))⁻¹ := by
  obtain ⟨b,hb⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually
    (eventually_gt_atTop (16 : ℝ))).exists
  have hbpos : 0 < b := by
    by_contra hn
    have : b = 0 := Nat.eq_zero_of_not_pos hn
    norm_num [this] at hb
  refine ⟨b,hbpos,?_⟩
  intro i j hij
  have hexp : l₀+b*i+b ≤ l₀+b*j := by
    have hh := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hij)
    simpa only [Nat.mul_succ, Nat.add_assoc] using Nat.add_le_add_left hh l₀
  have hp : (a^(l₀+b*i))*16 < a^(l₀+b*j) := by
    calc
      _ < (a^(l₀+b*i))*(a^b) := mul_lt_mul_of_pos_left hb (by positivity)
      _ = a^(l₀+b*i+b) := (pow_add ..).symm
      _ ≤ a^(l₀+b*j) := pow_le_pow_right₀ ha.le hexp
  have hap : 0 < a := zero_lt_one.trans ha
  rw [mul_inv_lt_iff₀ (pow_pos hap _)]
  rw [inv_mul_eq_div, lt_div_iff₀ (pow_pos hap _)]
  simpa only [mul_comm] using hp
end CannonScales
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
namespace CannonScalarLimit
theorem finite_measure_subsequence {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (μ : ℕ → FiniteMeasure X) (C : ℝ≥0) (hmass : ∀ n, (μ n).mass ≤ C) :
    ∃ ν : FiniteMeasure X, ν.mass ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨c, hc, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (s := Icc (0 : ℝ≥0) C) (x := fun n => (μ n).mass)
    (fun n => ⟨by positivity, hmass n⟩)
  obtain ⟨p, ψ, hψ, hp⟩ := CompactSpace.tendsto_subseq
    (fun n => (μ (φ n)).normalize)
  refine ⟨c • p.toFiniteMeasure, ?_, φ ∘ ψ, hφ.comp hψ, ?_⟩
  · change (c • p.toFiniteMeasure) univ ≤ C
    rw [FiniteMeasure.smul_apply]
    change c * p.toFiniteMeasure.mass ≤ C
    rw [ProbabilityMeasure.mass_toFiniteMeasure, mul_one]
    exact hc.2
  · have hm := hlim.comp hψ.tendsto_atTop
    have hpn := ProbabilityMeasure.toFiniteMeasure_continuous.tendsto p |>.comp hp
    have h := hm.smul hpn
    simpa only [Function.comp_def, ← FiniteMeasure.self_eq_mass_smul_normalize] using h
theorem scalar_subsequence {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X]
    (f : ℕ → C(X, ℝ)) (heq : Equicontinuous (fun n x => f n x))
    (hb : ∀ n x, f n x ∈ Icc (0 : ℝ) 1) :
    ∃ u : C(X, ℝ), (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 u) := by
  classical
  have : T2Space (UniformOnFun X ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_of_forall
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hcompact : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(X, ℝ) => (g : X → ℝ)) (𝔖 := {K | IsCompact K}) (fun _ h => h)
    · exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K hK
      have hindex : ∀ g : range f, ∃ n, f n = g.val := fun g => g.property
      choose index hindex using hindex
      have heq' := heq.comp index
      have heq'' : Equicontinuous (fun g : range f => (g.val : X → ℝ)) := by
        convert heq' using 1
        funext g x
        exact congrArg (fun h : C(X, ℝ) => h x) (hindex g).symm
      exact heq''.equicontinuousOn K
    · intro K hK x hx
      refine ⟨Icc (0 : ℝ) 1, isCompact_Icc, ?_⟩
      rintro g ⟨n,rfl⟩
      exact hb n x
  obtain ⟨u, hu, φ, hφ, ht⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨u, ?_, φ, hφ, ht⟩
  intro x
  have hclosed : IsClosed {g : C(X, ℝ) | g x ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (continuous_eval_const x)
  exact closure_minimal (by rintro g ⟨n,rfl⟩; exact hb n x) hclosed hu
public def osc {X : Type*} (K : Set X) (f : X → ℝ) : ℝ :=
  sSup (f '' K) - sInf (f '' K)
lemma continuous_osc {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {K : Set X} (hK : IsCompact K) :
    Continuous (fun f : C(X, ℝ) => osc K f) :=
  (hK.continuous_sSup continuous_eval).sub (hK.continuous_sInf continuous_eval)
lemma tendsto_osc {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {K : Set X} (hK : IsCompact K) {f : ℕ → C(X, ℝ)} {u : C(X, ℝ)}
    (hf : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun n => osc K (f n)) atTop (𝓝 (osc K u)) :=
  (continuous_osc hK).tendsto u |>.comp hf
theorem closed_domination_limit {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {K : Set X} (hK : IsClosed K)
    {a : ℕ → ℝ} {b C : ℝ} (ha : Tendsto a atTop (𝓝 b)) (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, a n ≤ C * (μ n K : ℝ)) :
    b ≤ C * (ν K : ℝ) := by
  rcases eq_or_lt_of_le hC with hC | hC
  · subst C
    simpa using le_of_tendsto ha (hbound.mono (by intro n hn; simpa using hn))
  have he : ∀ᶠ n in atTop,
      ENNReal.ofReal (a n / C) ≤ (μ n : Measure X) K := by
    filter_upwards [hbound] with n hn
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    apply ENNReal.ofReal_le_iff_le_toReal (by simp) |>.mpr
    change a n / C ≤ ((μ n K : ℝ≥0) : ℝ)
    exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hn)
  have ht := ENNReal.continuous_ofReal.tendsto (b / C) |>.comp (ha.div_const C)
  have hl := (Filter.limsup_le_limsup he).trans
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ hK)
  simp only [Function.comp_def] at ht
  rw [ht.limsup_eq] at hl
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hl
  have hh : b / C ≤ (ν K : ℝ) := by
    exact hreal
  exact (div_le_iff₀ hC).mp hh |>.trans_eq (mul_comm _ _)
theorem oscillation_measure_limit {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Set X} (hK : IsCompact K) {B : Set Y} (hB : IsClosed B)
    {f : ℕ → C(X, ℝ)} {u : C(X, ℝ)} (hf : Tendsto f atTop (𝓝 u))
    {μ : ℕ → FiniteMeasure Y} {ν : FiniteMeasure Y} (hμ : Tendsto μ atTop (𝓝 ν))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n in atTop, (osc K (f n)) ^ 2 ≤ C * (μ n B : ℝ)) :
    (osc K u) ^ 2 ≤ C * (ν B : ℝ) :=
  closed_domination_limit hμ hB ((tendsto_osc hK hf).pow 2) hC hb
end CannonScalarLimit
namespace CannonScalarLimit
open CannonAtomic CannonAnnularCompactness CannonScales Set Filter Metric Topology MeasureTheory
open scoped Classical
theorem atomic_record_equicontinuous {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (U : Set X)
    (Idx : ℕ → Type*) [∀ n, Fintype (Idx n)]
    (p : ∀ n, Idx n → X) (w : ∀ n, Idx n → ℝ)
    (f : ℕ → C(U, ℝ)) (N : ℕ → ℕ) (hN : StrictMono N)
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n)
    (a L A C : ℝ) (ha : 1 < a) (hL : 0 < L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (henergy : ∀ n, (∑ i, (w n i)^2) ≤ C/M (N n))
    (hrecord : ∀ n l, l ≤ N n → M (N n-l) ≤ M (N n))
    (hann : ∀ x : U, ∃ l₀ m₀ : ℕ, ∀ l, l₀ ≤ l → ∀ n, l+m₀ ≤ N n →
      ∀ y : U, dist y x < (a^l)⁻¹/(2*L) →
      (f n x-f n y)^2 ≤ A*M (N n-l)*
        (∑ i ∈ Finset.univ.filter (fun i =>
          (a^l)⁻¹/4 ≤ dist (p n i) x.val ∧ dist (p n i) x.val ≤ 4*(a^l)⁻¹), (w n i)^2)) :
    Equicontinuous (fun n x => f n x) := by
  intro x
  let μ : ℕ → FiniteMeasure X := fun n => atomic (p n) (w n) (M (N n)) (hM (N n)).le
  have hmass (n : ℕ) : ((μ n).mass : ℝ) ≤ C := mass_bound (p n) (w n) (M (N n))
    (hM (N n)) C (henergy n)
  apply equicontinuousAt_of_disjoint_measures (fun n x => f n x) x μ A C hA hC hmass
    (fun n => (f n).continuous.continuousAt)
  intro m
  obtain ⟨l₀,m₀,hann⟩ := hann x
  obtain ⟨b,hb,hspace⟩ := exists_spaced_geometric ha l₀
  let ell : Fin (m+1) → ℕ := fun i => l₀+b*i.val
  let S : Fin (m+1) → Set X := fun i => closedAnnulus x.val ((a^(ell i))⁻¹)
  have hmeas (i : Fin (m+1)) : MeasurableSet (S i) :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet
  refine ⟨S,hmeas,?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact annuli_disjoint x.val _ _ (hspace i j hij)
    · exact (annuli_disjoint x.val _ _ (hspace j i hij)).symm
  · intro i
    obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp
      (hN.tendsto_atTop.eventually (eventually_ge_atTop (ell i+m₀)))
    have hadelta : 0 < (a^(ell i))⁻¹/(2*L) := by positivity
    refine ⟨(a^(ell i))⁻¹/(2*L),hadelta,j₀,?_⟩
    intro n hn y hy
    have hnlarge := hj₀ n hn
    have hrec := hrecord n (ell i) (by omega)
    have hraw := hann (ell i) (Nat.le_add_right _ _) n hnlarge y hy
    have hbound := record_annular_bound (p n) (w n) (M (N n)) (M (N n-ell i))
      A (f n x-f n y) 1 (hM (N n)) hA zero_lt_one (by simpa using hrec)
      (S i) (hmeas i) (by
        convert hraw using 1; congr 2
        apply Finset.filter_congr
        intro j _
        rfl)
    simpa only [div_one] using hbound
end CannonScalarLimit
namespace CannonScalarLimit
open CannonAtomic CannonAnnularCompactness Set Filter Metric Topology MeasureTheory
open scoped NNReal ENNReal
open scoped Classical
theorem atomic_record_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (U : Set X) (hU : IsOpen U)
    (Idx : ℕ → Type*) [∀ n, Fintype (Idx n)]
    (p : ∀ n, Idx n → X) (w : ∀ n, Idx n → ℝ)
    (f : ℕ → C(U, ℝ)) (N : ℕ → ℕ) (hN : StrictMono N)
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n)
    (a L A C : ℝ) (ha : 1 < a) (hL : 0 < L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (henergy : ∀ n, (∑ i, (w n i)^2) ≤ C/M (N n))
    (hrecord : ∀ n l, l ≤ N n → M (N n-l) ≤ M (N n))
    (hann : ∀ x : U, ∃ l₀ m₀ : ℕ, ∀ l, l₀ ≤ l → ∀ n, l+m₀ ≤ N n →
      ∀ y : U, dist y x < (a^l)⁻¹/(2*L) →
      (f n x-f n y)^2 ≤ A*M (N n-l)*
        (∑ i ∈ Finset.univ.filter (fun i =>
          (a^l)⁻¹/4 ≤ dist (p n i) x.val ∧ dist (p n i) x.val ≤ 4*(a^l)⁻¹), (w n i)^2))
    (hvalues : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    (top bot : U) (htop : ∀ n, f n top = 0) (hbot : ∀ n, f n bot = 1) :
    let μ : ℕ → FiniteMeasure X := fun n => atomic (p n) (w n) (M (N n)) (hM (N n)).le
    ∃ u : C(U, ℝ), (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧ u top = 0 ∧ u bot = 1 ∧
      ∃ ν : FiniteMeasure X, (ν.mass : ℝ) ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (f ∘ φ) atTop (𝓝 u) ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  classical
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : Nonempty X := ⟨top.val⟩
  let μ : ℕ → FiniteMeasure X := fun n => atomic (p n) (w n) (M (N n)) (hM (N n)).le
  change ∃ u : C(U, ℝ), (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧ u top = 0 ∧ u bot = 1 ∧
    ∃ ν : FiniteMeasure X, (ν.mass : ℝ) ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (f ∘ φ) atTop (𝓝 u) ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν)
  have heq := atomic_record_equicontinuous U Idx p w f N hN M hM
    a L A C ha hL hA hC henergy hrecord hann
  obtain ⟨u,hu,φ,hφ,ht⟩ := scalar_subsequence f heq hvalues
  have hutop : u top = 0 := by
    have hh := (continuous_eval_const top).tendsto u |>.comp ht
    simp only [Function.comp_def,htop] at hh
    exact tendsto_nhds_unique hh (tendsto_const_nhds (x := (0 : ℝ)))
  have hubot : u bot = 1 := by
    have hh := (continuous_eval_const bot).tendsto u |>.comp ht
    simp only [Function.comp_def,hbot] at hh
    exact tendsto_nhds_unique hh (tendsto_const_nhds (x := (1 : ℝ)))
  let Cplus : ℝ≥0 := Real.toNNReal C
  have hCplus : (Cplus : ℝ) = C := Real.coe_toNNReal C hC
  have hmass (n : ℕ) : (μ n).mass ≤ Cplus := by
    apply NNReal.coe_le_coe.mp
    rw [hCplus]
    exact mass_bound (p n) (w n) (M (N n)) (hM (N n)) C (henergy n)
  obtain ⟨ν,hν,ψ,hψ,hconv⟩ := finite_measure_subsequence (μ ∘ φ) Cplus (fun n => hmass (φ n))
  refine ⟨u,hu,hutop,hubot,ν,?_,φ ∘ ψ,hφ.comp hψ,ht.comp hψ.tendsto_atTop,hconv⟩
  exact (NNReal.coe_le_coe.mpr hν).trans_eq hCplus
end CannonScalarLimit
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.InteriorScalar ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
namespace CannonScales
lemma inverse_scale_ratio {a : ℝ} (ha : 0 < a) {N l : ℕ} (hl : l ≤ N) :
    (a^N)⁻¹/(a^l)⁻¹ = (a^(N-l))⁻¹ := by
  have hp : a^N = a^(N-l)*a^l := by rw [← pow_add,Nat.sub_add_cancel hl]
  rw [hp,mul_inv]
  field_simp
lemma exists_ratio_threshold {a : ℝ} (ha : 1 < a) (A B : ℝ) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      (a^m)⁻¹ ≤ 1/2 ∧ A*(a^m)⁻¹ ≤ 1/4 ∧ B*(a^m)⁻¹ ≤ 1 := by
  have hzero := inverse_geometric_tendsto_zero ha
  have h₁ : ∀ᶠ m in Filter.atTop, (a^m)⁻¹ < 1/2 :=
    hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have h₂ : ∀ᶠ m in Filter.atTop, A*(a^m)⁻¹ < 1/4 :=
    (tendsto_const_nhds.mul hzero).eventually (gt_mem_nhds (by simp))
  have h₃ : ∀ᶠ m in Filter.atTop, B*(a^m)⁻¹ < 1 :=
    (tendsto_const_nhds.mul hzero).eventually (gt_mem_nhds (by simp))
  obtain ⟨m₀,hm₀⟩ := Filter.eventually_atTop.mp (h₁.and (h₂.and h₃))
  exact ⟨m₀,fun m hm => ⟨(hm₀ m hm).1.le,(hm₀ m hm).2.1.le,(hm₀ m hm).2.2.le⟩⟩
end CannonScales
namespace CannonApprox
open CannonGrid CannonChart CannonCharts CannonScales CannonPacking CannonAnnular
open Set Metric Filter Topology
public def interiorScalar {X ι : Type*} [MetricSpace X] [Fintype ι]
    (e : Square → X) (he : IsEmbedding e) (p : ι → X) (r : ℝ)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hadm : Admissible (fun i => e ⁻¹' ball (p i) (2*r)) ρ) (m : ℕ) (hm : 0 < m) :
    C(interior (range e),ℝ) :=
  onInterior e he ⟨scalar (fun i => e ⁻¹' ball (p i) (2*r)) ρ m hm,
    (scalar_properties _ ρ hρ hadm m hm).1⟩
theorem geometric_annular_tails {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d) (hdia : d < diam (univ : Set X))
    (a : ℝ) (ha : 1 < a) (Q : ℕ) (CP C c L : ℝ)
    (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (hC : 0 ≤ C) (hc : 0 < c) (hL : 1 ≤ L) (hdc : d ≤ c)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (hexp : ∀ (o : X) (l : ℕ), ∃ h : X → X, Continuous h ∧
      ∀ u v, dist u o ≤ 3*(a^l)⁻¹ → dist v o ≤ 3*(a^l)⁻¹ →
        dist (h u) (h v) ≤ C/(a^l)⁻¹*dist u v ∧
        c/(a^l)⁻¹*dist u v ≤ dist (h u) (h v))
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (hpsep : ∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹)
    (e : Square → X) (he : IsEmbedding e) (N : ℕ → ℕ)
    (ρ : ∀ n, ι (N n) → ℝ) (hρ : ∀ n i, 0 ≤ ρ n i)
    (hadm : ∀ n, Admissible (fun i => e ⁻¹' ball (p (N n) i) (2*(a^(N n))⁻¹)) (ρ n))
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (hmesh : ∀ n z, ∀ i : Index (3*m n), weight (3*m n) z i ≠ 0 →
      dist (e z) (e (vertex (3*m n) (by have := hm n; omega) i)) < (a^(N n))⁻¹) :
    let M := fun n => CannonCells.modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
    let f := fun n => interiorScalar e he (p (N n)) ((a^(N n))⁻¹)
      (ρ n) (hρ n) (hadm n) (m n) (hm n)
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x : interior (range e), ∃ l₀ m₀ : ℕ,
      ∀ l, l₀ ≤ l → ∀ n, l+m₀ ≤ N n → ∀ y : interior (range e),
        dist y x < (a^l)⁻¹/(2*L) →
        (f n x-f n y)^2 ≤ E*M (N n-l)*
          (∑ i ∈ Finset.univ.filter (fun i =>
            (a^l)⁻¹/4 ≤ dist (p (N n) i) x.val ∧ dist (p (N n) i) x.val ≤ 4*(a^l)⁻¹),
            (ρ n i)^2) := by
  classical
  let M := fun n => CannonCells.modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
  let f := fun n => interiorScalar e he (p (N n)) ((a^(N n))⁻¹)
    (ρ n) (hρ n) (hadm n) (m n) (hm n)
  obtain ⟨E,hE,hbound⟩ := exists_scalar_annular_constant Q CP C c L hpack hCP hC hc hL hpaths
  obtain ⟨d₁,hd₁,hdiam⟩ := exists_chart_lateral_diameter e he
  obtain ⟨m₀,hm₀⟩ := exists_ratio_threshold ha (L*(L*2+1)+3) (max (C+2) (max c 1))
  have hap : 0 < a := zero_lt_one.trans ha
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hcover (k : ℕ) (x : X) : ∃ i, x ∈ ball (p k i) (2*(a^k)⁻¹) := by
    obtain ⟨i,hi⟩ := hpnet k x
    refine ⟨i,?_⟩
    rw [mem_ball,dist_comm]
    exact hi.trans_lt (by have := inv_pos.mpr (pow_pos hap k); linarith)
  refine ⟨E,hE,fun x => ?_⟩
  obtain ⟨δ,hδ,hδball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp x.property)
  have hscl := inverse_geometric_tendsto_zero ha
  have hsmall : ∀ᶠ l in atTop, 4*(a^l)⁻¹ < min δ d₁ :=
    (tendsto_const_nhds.mul hscl).eventually (gt_mem_nhds (by simpa using lt_min hδ hd₁))
  obtain ⟨l₀,hl₀⟩ := eventually_atTop.mp hsmall
  refine ⟨l₀,m₀,fun l hl n hn y hy => ?_⟩
  let R := (a^l)⁻¹
  let r := (a^(N n))⁻¹
  have hR : 0 < R := inv_pos.mpr (pow_pos hap l)
  have hr : 0 < r := inv_pos.mpr (pow_pos hap (N n))
  have hln : l ≤ N n := by omega
  have hrat : r/R = (a^(N n-l))⁻¹ := inverse_scale_ratio hap hln
  have hconstraints := hm₀ (N n-l) (by omega)
  rw [← hrat] at hconstraints
  have hRone : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha.le)
  have hRd : 4*R < d₁ := (hl₀ l hl).trans_le (min_le_right _ _)
  have hchart : ball x.val (4*R) ⊆ range e := by
    intro z hz
    apply hδball
    exact (mem_ball.mp hz).trans ((hl₀ l hl).trans_le (min_le_left _ _))
  have hrR : r ≤ R/2 := by
    have hh := (div_le_iff₀ hR).mp hconstraints.1
    linarith
  have hAr : (L*(L*2+1)+3)*r ≤ R/4 := by
    have hh := (div_le_iff₀ hR).mp (show ((L*(L*2+1)+3)*r)/R ≤ 1/4 by
      simpa only [mul_div_assoc] using hconstraints.2.1)
    linarith
  obtain ⟨h,hh,hlocal⟩ := hexp x.val l
  obtain ⟨_,ω,hω,hωE⟩ := sphere_macro_modulus_minimum φ d hd hdia (p (N n-l))
    ((a^(N n-l))⁻¹) (hcover (N n-l))
  have hω' : MacroscopicAdmissible (p (N n-l)) (r/R) d ω := by
    simpa only [hrat] using hω
  obtain ⟨zx,hzx⟩ := interior_subset x.property
  obtain ⟨zy,hzy⟩ := interior_subset y.property
  have hzdist : dist x.val (e zy) ≤ R/(2*L) := by
    rw [hzy,dist_comm]
    exact hy.le
  have hzero : dist x.val (e zx) ≤ R/(2*L) := by rw [hzx,dist_self]; positivity
  have hlarge (u v : X) (hu : dist u x.val ≤ 2*R) (hv : dist v x.val ≤ 2*R)
      (huv : R ≤ dist u v) : d ≤ dist (h u) (h v) := by
    have hu' : dist u x.val ≤ 3*R := by linarith
    have hv' : dist v x.val ≤ 3*R := by linarith
    have hlow := (hlocal u v hu' hv').2
    calc
      d ≤ c := hdc
      _ = c/R*R := by field_simp
      _ ≤ c/R*dist u v := mul_le_mul_of_nonneg_left huv (div_nonneg hc.le hR.le)
      _ ≤ dist (h u) (h v) := hlow
  have hs : 0 < R/(2*L) := by positivity
  have hLs : L*(R/(2*L)) ≤ R/2 := by field_simp; linarith
  have hmain := hbound e he d₁ hdiam (p (N n-l)) (p (N n)) h hh x.val R r d (R/(2*L))
    hR hRone hRd hr hrR hAr hconstraints.2.2 hs hLs hchart
    (fun i j hij => by rw [hrat]; exact hpsep (N n-l) i j hij)
    (hpsep (N n)) (hpnet (N n))
    (fun u v hu hv => (hlocal u v hu hv).1)
    (fun u v hu hv => (hlocal u v hu hv).2) hlarge ω hω' (ρ n) (hρ n)
    (hadm n) (m n) (hm n) (hmesh n) zy zx hzdist hzero
  rw [hωE] at hmain
  have hfx : f n x = scalar (fun i => e ⁻¹' ball (p (N n) i) (2*r)) (ρ n) (m n) (hm n) zx := by
    change extend e _ x.val = _
    rw [← hzx]
    exact extend_apply e he.injective _ zx
  have hfy : f n y = scalar (fun i => e ⁻¹' ball (p (N n) i) (2*r)) (ρ n) (m n) (hm n) zy := by
    change extend e _ y.val = _
    rw [← hzy]
    exact extend_apply e he.injective _ zy
  change (f n x-f n y)^2 ≤ _
  rw [hfx,hfy]
  exact hmain
end CannonApprox
namespace CannonApprox
open CannonGrid CannonCharts CannonCells CannonPacking CannonChart
open Set Metric Filter Topology MeasureTheory
theorem geometric_scalar_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d) (hdia : d < diam (univ : Set X))
    (a : ℝ) (ha : 1 < a) (Q : ℕ) (CP C c L : ℝ)
    (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (hC : 0 ≤ C) (hc : 0 < c) (hL : 1 ≤ L) (hdc : d ≤ c)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (hexp : ∀ (o : X) (l : ℕ), ∃ h : X → X, Continuous h ∧
      ∀ u v, dist u o ≤ 3*(a^l)⁻¹ → dist v o ≤ 3*(a^l)⁻¹ →
        dist (h u) (h v) ≤ C/(a^l)⁻¹*dist u v ∧
        c/(a^l)⁻¹*dist u v ≤ dist (h u) (h v))
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (hpsep : ∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹)
    (lam : ℝ) (hlam : 1 ≤ lam)
    (hunbounded : ∀ B : ℝ, ∃ n,
      B < modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)/lam^n) :
    let M := fun n => modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
    ∃ e : Plane → X, ∃ he : IsOpenEmbedding e,
      ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (M ∘ N) atTop atTop ∧
        (∀ j l, l ≤ N j → M (N j-l) ≤ (lam^l)⁻¹*M (N j)) ∧
        ∃ ρ : (j : ℕ) → ι (N j) → ℝ, ∃ m : ℕ → ℕ, ∃ hm : ∀ j, 0 < m j,
        ∃ hρ : ∀ j i, 0 ≤ ρ j i,
        ∃ hadm : ∀ j, Admissible
            (fun i => (e ∘ squareMap) ⁻¹' ball (p (N j) i) (2*(a^(N j))⁻¹)) (ρ j),
          (∀ j, (∑ i, (ρ j i)^2) ≤ A/M (N j)) ∧
          (∀ j z, ∀ i : Index (3*m j), weight (3*m j) z i ≠ 0 →
            dist ((e ∘ squareMap) z)
              ((e ∘ squareMap) (vertex (3*m j) (by have := hm j; omega) i)) < (a^(N j))⁻¹) ∧
          let f := fun j => interiorScalar (e ∘ squareMap)
            (he.isEmbedding.comp squareMap_embedding) (p (N j)) ((a^(N j))⁻¹)
            (ρ j) (hρ j) (hadm j) (m j) (hm j)
          let μ := fun j => CannonAtomic.atomic (p (N j)) (ρ j) (M (N j))
            (by
              apply Real.sInf_nonneg
              rintro t ⟨w,_,rfl⟩
              exact sq_nonneg _)
          ∃ u : C(interior (range (e ∘ squareMap)), ℝ),
            (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧
            (∃ top bot, u top = 0 ∧ u bot = 1) ∧
            ∃ ν : FiniteMeasure X, (ν.mass : ℝ) ≤ A ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
              Tendsto (f ∘ ψ) atTop (𝓝 u) ∧ Tendsto (μ ∘ ψ) atTop (𝓝 ν) := by
  classical
  let M := fun n => modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
  have hap : 0 < a := zero_lt_one.trans ha
  have hr (n : ℕ) : 0 < (a^n)⁻¹ := inv_pos.mpr (pow_pos hap n)
  have hcover (n : ℕ) (x : X) : ∃ i, x ∈ ball (p n i) (2*(a^n)⁻¹) := by
    obtain ⟨i,hi⟩ := hpnet n x
    exact ⟨i, show dist x (p n i) < 2*(a^n)⁻¹ by
      rw [dist_comm]; linarith [hr n]⟩
  have hM (n : ℕ) : 0 < M n :=
    (sphere_macro_modulus_minimum φ d hd hdia (p n) ((a^n)⁻¹) (hcover n)).1
  obtain ⟨e,he,A,hA,N,hN,hNM,hrec,ρ,m,hm,hdata⟩ :=
    record_scalar_sequence φ d hd ι p (fun n => (a^n)⁻¹) hr hcover hM lam hlam hunbounded
  let E := e ∘ squareMap
  have hE : IsEmbedding E := he.isEmbedding.comp squareMap_embedding
  have hρ (j : ℕ) := (hdata j).1
  have hadm (j : ℕ) := (hdata j).2.1
  have henergy (j : ℕ) := (hdata j).2.2.1
  have hmesh (j : ℕ) := (hdata j).2.2.2
  let f := fun j => interiorScalar E hE (p (N j)) ((a^(N j))⁻¹)
    (ρ j) (hρ j) (hadm j) (m j) (hm j)
  obtain ⟨B,hB,hann⟩ := geometric_annular_tails φ d hd hdia a ha Q CP C c L
    hpack hCP hC hc hL hdc hpaths hexp ι p hpsep hpnet E hE N ρ hρ hadm m hm hmesh
  have hf (j : ℕ) (x : interior (range E)) : f j x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨z,hz⟩ := interior_subset x.property
    change extend E _ x.val ∈ _
    rw [← hz,extend_apply E hE.injective]
    exact (scalar_properties _ (ρ j) (hρ j) (hadm j) (m j) (hm j)).2.1 z
  let zt : Square := (⟨1/2,by norm_num⟩,⟨1/6,by norm_num⟩)
  let zb : Square := (⟨1/2,by norm_num⟩,⟨5/6,by norm_num⟩)
  have hzt : E zt ∈ interior (range E) := chart_square_interior e he
    (by norm_num [zt]) (by norm_num [zt])
  have hzb : E zb ∈ interior (range E) := chart_square_interior e he
    (by norm_num [zb]) (by norm_num [zb])
  let top : interior (range E) := ⟨E zt,hzt⟩
  let bot : interior (range E) := ⟨E zb,hzb⟩
  have htop (j : ℕ) : f j top = 0 := by
    change extend E _ (E zt) = _
    rw [extend_apply E hE.injective]
    apply (scalar_properties _ (ρ j) (hρ j) (hadm j) (m j) (hm j)).2.2.1
    norm_num [zt,CannonLevel.topBand]
  have hbot (j : ℕ) : f j bot = 1 := by
    change extend E _ (E zb) = _
    rw [extend_apply E hE.injective]
    apply (scalar_properties _ (ρ j) (hρ j) (hadm j) (m j) (hm j)).2.2.2
    norm_num [zb,CannonLevel.bottomBand]
  have hrec' (j l : ℕ) (hl : l ≤ N j) : M (N j-l) ≤ M (N j) := by
    have hle : (lam^l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hlam)
    exact (hrec j l hl).trans (by nlinarith [hM (N j)])
  obtain ⟨u,hu,hut,hub,ν,hν,ψ,hψ,hfconv,hμconv⟩ :=
    CannonScalarLimit.atomic_record_limit (interior (range E)) isOpen_interior
      (fun j => ι (N j)) (fun j => p (N j)) ρ f N hN M hM a L B A ha
      (zero_lt_one.trans_le hL) hB hA.le henergy hrec' hann hf top bot htop hbot
  exact ⟨e,he,A,hA,N,hN,hNM,hrec,ρ,m,hm,hρ,hadm,henergy,hmesh,
    u,hu,⟨top,bot,hut,hub⟩,ν,hν,ψ,hψ,hfconv,hμconv⟩
end CannonApprox
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.GeometricAnnularCompactTails ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
namespace CannonApprox
open CannonGrid CannonChart CannonCharts CannonScales CannonPacking CannonAnnular
open Set Metric Filter Topology
theorem geometric_annular_compact_tails {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d) (hdia : d < diam (univ : Set X))
    (a : ℝ) (ha : 1 < a) (Q : ℕ) (CP C c L : ℝ)
    (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (hC : 0 ≤ C) (hc : 0 < c) (hL : 1 ≤ L) (hdc : d ≤ c)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (hexp : ∀ (o : X) (l : ℕ), ∃ h : X → X, Continuous h ∧
      ∀ u v, dist u o ≤ 3*(a^l)⁻¹ → dist v o ≤ 3*(a^l)⁻¹ →
        dist (h u) (h v) ≤ C/(a^l)⁻¹*dist u v ∧
        c/(a^l)⁻¹*dist u v ≤ dist (h u) (h v))
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (hpsep : ∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹)
    (e : Square → X) (he : IsEmbedding e) (N : ℕ → ℕ)
    (ρ : ∀ n, ι (N n) → ℝ) (hρ : ∀ n i, 0 ≤ ρ n i)
    (hadm : ∀ n, Admissible (fun i => e ⁻¹' ball (p (N n) i) (2*(a^(N n))⁻¹)) (ρ n))
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (hmesh : ∀ n z, ∀ i : Index (3*m n), weight (3*m n) z i ≠ 0 →
      dist (e z) (e (vertex (3*m n) (by have := hm n; omega) i)) < (a^(N n))⁻¹) :
    let M := fun n => CannonCells.modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
    let f := fun n => interiorScalar e he (p (N n)) ((a^(N n))⁻¹)
      (ρ n) (hρ n) (hadm n) (m n) (hm n)
    ∃ E : ℝ, 0 ≤ E ∧ ∀ K : Set X, IsCompact K → K ⊆ interior (range e) →
      ∃ l₀ m₀ : ℕ, ∀ l, l₀ ≤ l → ∀ n, l+m₀ ≤ N n → ∀ o ∈ K,
      ∀ x y : interior (range e),
        dist x.val o ≤ (a^l)⁻¹/(2*L) → dist y.val o ≤ (a^l)⁻¹/(2*L) →
        (f n x-f n y)^2 ≤ E*M (N n-l)*
          (∑ i ∈ Finset.univ.filter (fun i =>
            (a^l)⁻¹/4 ≤ dist (p (N n) i) o ∧ dist (p (N n) i) o ≤ 4*(a^l)⁻¹),
            (ρ n i)^2) := by
  classical
  let M := fun n => CannonCells.modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
  let f := fun n => interiorScalar e he (p (N n)) ((a^(N n))⁻¹)
    (ρ n) (hρ n) (hadm n) (m n) (hm n)
  obtain ⟨E,hE,hbound⟩ := exists_scalar_annular_constant Q CP C c L hpack hCP hC hc hL hpaths
  obtain ⟨d₁,hd₁,hdiam⟩ := exists_chart_lateral_diameter e he
  obtain ⟨m₀,hm₀⟩ := exists_ratio_threshold ha (L*(L*2+1)+3) (max (C+2) (max c 1))
  have hap : 0 < a := zero_lt_one.trans ha
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hcover (k : ℕ) (x : X) : ∃ i, x ∈ ball (p k i) (2*(a^k)⁻¹) := by
    obtain ⟨i,hi⟩ := hpnet k x
    refine ⟨i,?_⟩
    rw [mem_ball,dist_comm]
    exact hi.trans_lt (by have := inv_pos.mpr (pow_pos hap k); linarith)
  refine ⟨E,hE,fun K hK hKU => ?_⟩
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_thickening_subset_open isOpen_interior hKU
  have hscl := inverse_geometric_tendsto_zero ha
  have hsmall : ∀ᶠ l in atTop, 4*(a^l)⁻¹ < min δ d₁ :=
    (tendsto_const_nhds.mul hscl).eventually (gt_mem_nhds (by simpa using lt_min hδ hd₁))
  obtain ⟨l₀,hl₀⟩ := eventually_atTop.mp hsmall
  refine ⟨l₀,m₀,fun l hl n hn o ho x y hx hy => ?_⟩
  let R := (a^l)⁻¹
  let r := (a^(N n))⁻¹
  have hR : 0 < R := inv_pos.mpr (pow_pos hap l)
  have hr : 0 < r := inv_pos.mpr (pow_pos hap (N n))
  have hln : l ≤ N n := by omega
  have hrat : r/R = (a^(N n-l))⁻¹ := inverse_scale_ratio hap hln
  have hconstraints := hm₀ (N n-l) (by omega)
  rw [← hrat] at hconstraints
  have hRone : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha.le)
  have hRd : 4*R < d₁ := (hl₀ l hl).trans_le (min_le_right _ _)
  have hchart : ball o (4*R) ⊆ range e := by
    intro z hz
    apply interior_subset
    apply hδU
    exact mem_thickening_iff.mpr ⟨o,ho,
      (mem_ball.mp hz).trans ((hl₀ l hl).trans_le (min_le_left _ _))⟩
  have hrR : r ≤ R/2 := by
    have hh := (div_le_iff₀ hR).mp hconstraints.1
    linarith
  have hAr : (L*(L*2+1)+3)*r ≤ R/4 := by
    have hh := (div_le_iff₀ hR).mp (show ((L*(L*2+1)+3)*r)/R ≤ 1/4 by
      simpa only [mul_div_assoc] using hconstraints.2.1)
    linarith
  obtain ⟨h,hh,hlocal⟩ := hexp o l
  obtain ⟨_,ω,hω,hωE⟩ := sphere_macro_modulus_minimum φ d hd hdia (p (N n-l))
    ((a^(N n-l))⁻¹) (hcover (N n-l))
  have hω' : MacroscopicAdmissible (p (N n-l)) (r/R) d ω := by
    simpa only [hrat] using hω
  obtain ⟨zx,hzx⟩ := interior_subset x.property
  obtain ⟨zy,hzy⟩ := interior_subset y.property
  have hzdist : dist o (e zy) ≤ R/(2*L) := by
    rw [hzy,dist_comm]
    exact hy
  have hzero : dist o (e zx) ≤ R/(2*L) := by
    rw [hzx,dist_comm]
    exact hx
  have hlarge (u v : X) (hu : dist u o ≤ 2*R) (hv : dist v o ≤ 2*R)
      (huv : R ≤ dist u v) : d ≤ dist (h u) (h v) := by
    have hu' : dist u o ≤ 3*R := by linarith
    have hv' : dist v o ≤ 3*R := by linarith
    have hlow := (hlocal u v hu' hv').2
    calc
      d ≤ c := hdc
      _ = c/R*R := by field_simp
      _ ≤ c/R*dist u v := mul_le_mul_of_nonneg_left huv (div_nonneg hc.le hR.le)
      _ ≤ dist (h u) (h v) := hlow
  have hs : 0 < R/(2*L) := by positivity
  have hLs : L*(R/(2*L)) ≤ R/2 := by field_simp; linarith
  have hmain := hbound e he d₁ hdiam (p (N n-l)) (p (N n)) h hh o R r d (R/(2*L))
    hR hRone hRd hr hrR hAr hconstraints.2.2 hs hLs hchart
    (fun i j hij => by rw [hrat]; exact hpsep (N n-l) i j hij)
    (hpsep (N n)) (hpnet (N n))
    (fun u v hu hv => (hlocal u v hu hv).1)
    (fun u v hu hv => (hlocal u v hu hv).2) hlarge ω hω' (ρ n) (hρ n)
    (hadm n) (m n) (hm n) (hmesh n) zy zx hzdist hzero
  rw [hωE] at hmain
  have hfx : f n x = scalar (fun i => e ⁻¹' ball (p (N n) i) (2*r)) (ρ n) (m n) (hm n) zx := by
    change extend e _ x.val = _
    rw [← hzx]
    exact extend_apply e he.injective _ zx
  have hfy : f n y = scalar (fun i => e ⁻¹' ball (p (N n) i) (2*r)) (ρ n) (m n) (hm n) zy := by
    change extend e _ y.val = _
    rw [← hzy]
    exact extend_apply e he.injective _ zy
  change (f n x-f n y)^2 ≤ _
  rw [hfx,hfy]
  exact hmain
end CannonApprox
open Set Filter Topology TopologicalSpace Metric
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.GeometricRecordAnnuli ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Set Filter Topology TopologicalSpace Metric
namespace CannonApprox
open CannonGrid CannonChart CannonCharts CannonScales CannonPacking CannonAnnular
open Set Metric Filter Topology MeasureTheory
theorem geometric_record_annuli {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d) (hdia : d < diam (univ : Set X))
    (a : ℝ) (ha : 1 < a) (Q : ℕ) (CP C c L : ℝ)
    (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (hC : 0 ≤ C) (hc : 0 < c) (hL : 1 ≤ L) (hdc : d ≤ c)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (hexp : ∀ (o : X) (l : ℕ), ∃ h : X → X, Continuous h ∧
      ∀ u v, dist u o ≤ 3*(a^l)⁻¹ → dist v o ≤ 3*(a^l)⁻¹ →
        dist (h u) (h v) ≤ C/(a^l)⁻¹*dist u v ∧
        c/(a^l)⁻¹*dist u v ≤ dist (h u) (h v))
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (hpsep : ∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹)
    (e : Square → X) (he : IsEmbedding e) (N : ℕ → ℕ)
    (ρ : ∀ n, ι (N n) → ℝ) (hρ : ∀ n i, 0 ≤ ρ n i)
    (hadm : ∀ n, Admissible (fun i => e ⁻¹' ball (p (N n) i) (2*(a^(N n))⁻¹)) (ρ n))
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (hmesh : ∀ n z, ∀ i : Index (3*m n), weight (3*m n) z i ≠ 0 →
      dist (e z) (e (vertex (3*m n) (by have := hm n; omega) i)) < (a^(N n))⁻¹)
    (lam : ℝ) (hlam : 1 ≤ lam)
    (hrecord : ∀ n l, l ≤ N n →
      CannonCells.modulus (fun i => ball (p (N n-l) i) (2*(a^(N n-l))⁻¹)) (largeFamily d) ≤
      (lam^l)⁻¹*CannonCells.modulus (fun i => ball (p (N n) i) (2*(a^(N n))⁻¹)) (largeFamily d)) :
    let M := fun n => CannonCells.modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
    let f := fun n => interiorScalar e he (p (N n)) ((a^(N n))⁻¹)
      (ρ n) (hρ n) (hadm n) (m n) (hm n)
    let μ := fun n => CannonAtomic.atomic (p (N n)) (ρ n) (M (N n))
      (by apply Real.sInf_nonneg; rintro t ⟨w,_,rfl⟩; exact sq_nonneg _)
    ∃ E : ℝ, 0 ≤ E ∧ ∀ K : Set X, IsCompact K → K ⊆ interior (range e) →
      ∃ l₀ m₀ : ℕ, ∀ l, l₀ ≤ l → ∀ n, l+m₀ ≤ N n → ∀ o ∈ K,
      ∀ x y : interior (range e),
        dist x.val o ≤ (a^l)⁻¹/(2*L) → dist y.val o ≤ (a^l)⁻¹/(2*L) →
        (f n x-f n y)^2 ≤ (E/(lam^l)) *
          (μ n {z | (a^l)⁻¹/4 ≤ dist z o ∧ dist z o ≤ 4*(a^l)⁻¹} : ℝ) := by
  classical
  let M := fun n => CannonCells.modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
  obtain ⟨E,hE,hann⟩ := geometric_annular_compact_tails φ d hd hdia a ha Q CP C c L
    hpack hCP hC hc hL hdc hpaths hexp ι p hpsep hpnet e he N ρ hρ hadm m hm hmesh
  refine ⟨E,hE,fun K hK hKU => ?_⟩
  obtain ⟨l₀,m₀,hann⟩ := hann K hK hKU
  refine ⟨l₀,m₀,fun l hl n hn o ho x y hx hy => ?_⟩
  have hap : 0 < a := zero_lt_one.trans ha
  have hM : 0 < M (N n) := (sphere_macro_modulus_minimum φ d hd hdia (p (N n))
    ((a^(N n))⁻¹) (fun z => by
      obtain ⟨i,hi⟩ := hpnet (N n) z
      refine ⟨i,?_⟩
      rw [mem_ball,dist_comm]
      exact hi.trans_lt (by have := inv_pos.mpr (pow_pos hap (N n)); linarith))).1
  have hrec : M (N n-l) ≤ M (N n)/(lam^l) := by
    simpa only [inv_mul_eq_div] using hrecord n l (by omega)
  have hS : MeasurableSet {z : X | (a^l)⁻¹/4 ≤ dist z o ∧ dist z o ≤ 4*(a^l)⁻¹} :=
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)).measurableSet
  exact CannonAtomic.record_annular_bound (p (N n)) (ρ n) (M (N n)) (M (N n-l)) E
    _ (lam^l) hM hE (pow_pos (zero_lt_one.trans_le hlam) l) hrec _ hS
    (by
      convert hann l hl n hn o ho x y hx hy using 1
      congr 2
      ext i
      simp only [Finset.mem_filter, Set.mem_ofPred_eq])
end CannonApprox
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.ConnectedLimit ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Set Filter Topology TopologicalSpace Metric
namespace CannonContinuumLimit
lemma connected_limit {X : Type*} [MetricSpace X]
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hlim : Tendsto K atTop (𝓝 L)) (hc : ∀ n, IsConnected (K n : Set X)) :
    IsConnected (L : Set X) := by
  refine ⟨L.nonempty, ?_⟩
  intro U V hU hV hcover hLU hLV
  by_contra hn
  obtain ⟨A, B, hA, hB, hAU, hBV, hAB⟩ :=
    L.isCompact.binary_compact_cover hU hV hcover
  have hdis : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    exact hn ⟨x, by rw [hAB]; exact Or.inl hxA, hAU hxA, hBV hxB⟩
  obtain ⟨U', V', hU', hV', hAU', hBV', hdis'⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed hA hB hB.isClosed hdis
  have hc' : (L : Set X) ⊆ U' ∪ V' := by
    rw [hAB]
    exact union_subset_union hAU' hBV'
  have hLU' : ((L : Set X) ∩ U').Nonempty := by
    obtain ⟨x,hxL,hxU⟩ := hLU
    have hxA : x ∈ A := by
      rcases (show x ∈ A ∪ B by rwa [← hAB]) with h | h
      · exact h
      · exact False.elim (hn ⟨x,hxL,hxU,hBV h⟩)
    exact ⟨x,hxL,hAU' hxA⟩
  have hLV' : ((L : Set X) ∩ V').Nonempty := by
    obtain ⟨x,hxL,hxV⟩ := hLV
    have hxB : x ∈ B := by
      rcases (show x ∈ A ∪ B by rwa [← hAB]) with h | h
      · exact False.elim (hn ⟨x,hxL,hAU h,hxV⟩)
      · exact h
    exact ⟨x,hxL,hBV' hxB⟩
  have he₁ : ∀ᶠ n in atTop, (K n : Set X) ⊆ U' ∪ V' := hlim ((NonemptyCompacts.isOpen_subsets_of_isOpen (hU'.union hV')).mem_nhds hc')
  have he₂ : ∀ᶠ n in atTop, ((K n : Set X) ∩ U').Nonempty := hlim ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU').mem_nhds hLU')
  have he₃ : ∀ᶠ n in atTop, ((K n : Set X) ∩ V').Nonempty := hlim ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV').mem_nhds hLV')
  obtain ⟨n,hn₁,hn₂,hn₃⟩ := (he₁.and (he₂.and he₃)).exists
  obtain ⟨x,_,hxU,hxV⟩ := (hc n).2 U' V' hU' hV' hn₁ hn₂ hn₃
  exact disjoint_left.mp hdis' hxU hxV
lemma diam_le_add_dist {X : Type*} [MetricSpace X] (K L : NonemptyCompacts X) :
    diam (K : Set X) ≤ diam (L : Set X) + 2 * dist K L := by
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨x',hx',hxx'⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  obtain ⟨y',hy',hyy'⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty y
  have hfin : hausdorffEDist (K : Set X) L ≠ ⊤ := edist_ne_top K L
  have hxD := infDist_le_hausdorffDist_of_mem hx hfin
  have hyD := infDist_le_hausdorffDist_of_mem hy hfin
  rw [hxx'] at hxD
  rw [hyy'] at hyD
  have hxy := dist_le_diam_of_mem L.isCompact.isBounded hx' hy'
  have htri := dist_triangle4 x x' y' y
  rw [dist_comm y' y] at htri
  change dist x x' ≤ dist K L at hxD
  change dist y y' ≤ dist K L at hyD
  linarith
lemma diameter_limit {X : Type*} [MetricSpace X]
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hlim : Tendsto K atTop (𝓝 L)) {d : ℝ}
    (hd : ∀ᶠ n in atTop, d ≤ diam (K n : Set X)) :
    d ≤ diam (L : Set X) := by
  have ht : Tendsto (fun n => diam (L : Set X) + 2 * dist (K n) L)
      atTop (𝓝 (diam (L : Set X))) := by
    have hdist : Tendsto (fun n => dist (K n) L) atTop (𝓝 0) := by
      simpa using hlim.dist (tendsto_const_nhds (x := L))
    simpa using (tendsto_const_nhds (x := diam (L : Set X))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hdist)
  exact ge_of_tendsto ht (hd.mono (fun n hn => hn.trans (diam_le_add_dist (K n) L)))
lemma approximating_points {X : Type*} [MetricSpace X]
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hlim : Tendsto K atTop (𝓝 L)) {x : X} (hx : x ∈ L) :
    ∃ y : ℕ → X, (∀ n, y n ∈ K n) ∧ Tendsto y atTop (𝓝 x) := by
  choose y hy hdist using fun n => (K n).isCompact.exists_infDist_eq_dist (K n).nonempty x
  refine ⟨y,hy,?_⟩
  have ht := (lipschitz_infDist_set x).continuous.tendsto L |>.comp hlim
  rw [infDist_zero_of_mem hx] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, hdist, dist_comm] using ht
lemma level_limit {X : Type*} [MetricSpace X]
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hlim : Tendsto K atTop (𝓝 L)) {U : Set X} (hU : IsOpen U)
    {f : ℕ → X → ℝ} {u : X → ℝ} (hcont : ContinuousOn u U)
    (hf : TendstoLocallyUniformlyOn f u atTop U) {t : ℝ}
    (hlevel : ∀ n, ∀ x ∈ K n, f n x = t) :
    ∀ x ∈ (L : Set X) ∩ U, u x = t := by
  intro x hx
  obtain ⟨y,hy,ht⟩ := approximating_points hlim hx.1
  have ht' : Tendsto y atTop (𝓝[U] x) := by rwa [hU.nhdsWithin_eq hx.2]
  have h := hf.tendsto_comp (hcont x hx.2) hx.2 ht'
  have he : (fun n => f n (y n)) = fun _ => t := funext (fun n => hlevel n (y n) (hy n))
  rw [he] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)
lemma closed_meeting_limit {X : Type*} [MetricSpace X]
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hlim : Tendsto K atTop (𝓝 L)) {P : Set X} (hP : IsClosed P)
    (hmeet : ∀ᶠ n in atTop, ((K n : Set X) ∩ P).Nonempty) :
    ((L : Set X) ∩ P).Nonempty :=
  (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hP).mem_of_tendsto hlim hmeet
theorem continuum_subsequence {X : Type*} [MetricSpace X] [CompactSpace X]
    (K : ℕ → NonemptyCompacts X) (hc : ∀ n, IsConnected (K n : Set X))
    {d : ℝ} (hd : ∀ n, d ≤ diam (K n : Set X)) :
    ∃ L : NonemptyCompacts X, IsConnected (L : Set X) ∧ d ≤ diam (L : Set X) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (K ∘ φ) atTop (𝓝 L) := by
  obtain ⟨L,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq K
  exact ⟨L,connected_limit ht (fun n => hc (φ n)),
    diameter_limit ht (Eventually.of_forall (fun n => hd (φ n))),φ,hφ,ht⟩
end CannonContinuumLimit
namespace CannonContinuumLimit
open Set Metric Filter Topology
theorem domain_level_limit {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {U : Set X} (hU : IsOpen U) {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hK : Tendsto K atTop (𝓝 L)) {f : ℕ → C(U,ℝ)} {u : C(U,ℝ)}
    (hf : Tendsto f atTop (𝓝 u)) {t : ℝ}
    (hlevel : ∀ n (x : U), x.val ∈ K n → f n x = t) :
    ∀ x : U, x.val ∈ L → u x = t := by
  classical
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  intro x hx
  obtain ⟨y,hy,hyt⟩ := approximating_points hK hx
  have hyU : ∀ᶠ n in atTop, y n ∈ U := hyt.eventually (hU.mem_nhds x.property)
  let ys : ℕ → U := fun n => if h : y n ∈ U then ⟨y n,h⟩ else x
  have hys : Tendsto ys atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply Tendsto.congr' _ hyt
    filter_upwards [hyU] with n hn
    simp [ys,hn]
  have ht : Tendsto (fun n => f n (ys n)) atTop (𝓝 (u x)) :=
    continuous_eval.tendsto (u,x) |>.comp (hf.prodMk_nhds hys)
  have he : (fun n => f n (ys n)) =ᶠ[atTop] fun _ => t := by
    filter_upwards [hyU] with n hn
    simp only [ys,dif_pos hn]
    exact hlevel n ⟨y n,hn⟩ (hy n)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
theorem straddling_continua_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    {U : Set X} (hU : IsOpen U) (Q : Set X) (hQ : IsClosed Q)
    (K : ℕ → NonemptyCompacts X) (hc : ∀ n, IsConnected (K n : Set X))
    (hsub : ∀ n, (K n : Set X) ⊆ Q) {d : ℝ} (hd : ∀ n, d ≤ diam (K n : Set X))
    {f : ℕ → C(U,ℝ)} {u : C(U,ℝ)} (hf : Tendsto f atTop (𝓝 u)) {t : ℝ}
    (hlevel : ∀ n (x : U), x.val ∈ K n → f n x = t)
    (hhit : ∀ n {x y : U} (p : Path x y), f n x < t → t < f n y →
      ∃ s, (p s).val ∈ K n) :
    ∃ L : NonemptyCompacts X, IsConnected (L : Set X) ∧ (L : Set X) ⊆ Q ∧
      d ≤ diam (L : Set X) ∧ (∀ x : U, x.val ∈ L → u x = t) ∧
      ∀ {x y : U} (p : Path x y), u x < t → t < u y → ∃ s, (p s).val ∈ L := by
  obtain ⟨L,hLc,hLd,ψ,hψ,hKL⟩ := continuum_subsequence K hc hd
  have hLQ : (L : Set X) ⊆ Q := by
    intro x hx
    obtain ⟨y,hy,hyt⟩ := approximating_points hKL hx
    exact hQ.mem_of_tendsto hyt (Eventually.of_forall (fun n => hsub _ (hy n)))
  refine ⟨L,hLc,hLQ,hLd,domain_level_limit hU hKL (hf.comp hψ.tendsto_atTop)
    (fun n x hx => hlevel _ x hx),?_⟩
  intro x y p hx hy
  let P : Set X := range (fun s => (p s).val)
  have hPc : IsCompact P := isCompact_range (continuous_subtype_val.comp p.continuous)
  have hxev : ∀ᶠ n in atTop, f (ψ n) x < t :=
    ((continuous_eval_const x).tendsto u |>.comp (hf.comp hψ.tendsto_atTop)).eventually_lt_const hx
  have hyev : ∀ᶠ n in atTop, t < f (ψ n) y :=
    ((continuous_eval_const y).tendsto u |>.comp (hf.comp hψ.tendsto_atTop)).eventually_const_lt hy
  have hmeet : ∀ᶠ n in atTop, ((K (ψ n) : Set X) ∩ P).Nonempty := by
    filter_upwards [hxev,hyev] with n hn₁ hn₂
    obtain ⟨s,hs⟩ := hhit (ψ n) p hn₁ hn₂
    exact ⟨(p s).val,hs,⟨s,rfl⟩⟩
  obtain ⟨z,hz,⟨s,hs⟩⟩ := closed_meeting_limit hKL hPc.isClosed hmeet
  refine ⟨s,?_⟩
  cases hs
  exact hz
end CannonContinuumLimit
namespace CannonApprox
open CannonGrid CannonChart CannonLevel CannonContinuumLimit
open Set Metric Filter Topology TopologicalSpace
theorem constructed_scalar_continua {X : Type*} [MetricSpace X] [CompactSpace X]
    (e : Square → X) (he : IsEmbedding e)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X) (r : ℕ → ℝ)
    (ρ : ∀ n, ι n → ℝ) (hρ : ∀ n i, 0 ≤ ρ n i)
    (hadm : ∀ n, Admissible (fun i => e ⁻¹' ball (p n i) (2*r n)) (ρ n))
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (u : C(interior (range e),ℝ))
    (hf : Tendsto (fun n => interiorScalar e he (p n) (r n)
        (ρ n) (hρ n) (hadm n) (m n) (hm n)) atTop (𝓝 u)) :
    ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ t ∈ Ioo (0:ℝ) 1,
      ∃ A : Set X, IsCompact A ∧ IsConnected A ∧ A ⊆ e '' centralRectangle ∧
        d₁ ≤ diam A ∧ (∀ x : interior (range e), x.val ∈ A → u x = t) ∧
        ∀ {x y : interior (range e)} (p : Path x y),
          u x < t → t < u y → ∃ s, (p s).val ∈ A := by
  classical
  obtain ⟨d₁,hd₁,hdiam⟩ := exists_chart_lateral_diameter e he
  refine ⟨d₁,hd₁,fun t ht => ?_⟩
  choose A hAc hAconn hAQ hAd hAlevel hAhit using fun n =>
    scalar_ambient_level e he (fun i => e ⁻¹' ball (p n i) (2*r n))
      (ρ n) (hρ n) (hadm n) (m n) (hm n) d₁ hdiam t ht
  let K : ℕ → NonemptyCompacts X := fun n => ⟨⟨A n,hAc n⟩,(hAconn n).1⟩
  have hcentral : IsCompact centralRectangle :=
    (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)).isCompact
  have hQ : IsClosed (e '' centralRectangle) :=
    (hcentral.image he.continuous).isClosed
  have hhit (n : ℕ) {x y : interior (range e)} (q : Path x y)
      (hx : interiorScalar e he (p n) (r n) (ρ n) (hρ n) (hadm n) (m n) (hm n) x < t)
      (hy : t < interiorScalar e he (p n) (r n) (ρ n) (hρ n) (hadm n) (m n) (hm n) y) :
      ∃ s, (q s).val ∈ K n := by
    obtain ⟨a,ha⟩ := interior_subset x.property
    obtain ⟨b,hb⟩ := interior_subset y.property
    let q' : Path (e a) (e b) := (q.map continuous_subtype_val).cast ha hb
    have hx' : scalar (fun i => e ⁻¹' ball (p n i) (2*r n)) (ρ n) (m n) (hm n) a < t := by
      change extend e _ x.val < t at hx
      rw [← ha,extend_apply e he.injective] at hx
      exact hx
    have hy' : t < scalar (fun i => e ⁻¹' ball (p n i) (2*r n)) (ρ n) (m n) (hm n) b := by
      change t < extend e _ y.val at hy
      rw [← hb,extend_apply e he.injective] at hy
      exact hy
    exact hAhit n q' (fun s => interior_subset (q s).property) hx' hy'
  obtain ⟨L,hLc,hLQ,hLd,hLl,hLhit⟩ := straddling_continua_limit isOpen_interior
    (e '' centralRectangle) hQ K hAconn hAQ hAd hf (fun n x hx => hAlevel n x hx) hhit
  exact ⟨L,L.isCompact,hLc,hLQ,hLd,hLl,hLhit⟩
end CannonApprox
namespace CannonMeasureOscillation
open CannonScalarLimit Metric
lemma inverse_geometric_near {a s : ℝ} (ha : 1 < a) (l₀ : ℕ) (hs : 0 < s)
    (hsmall : s ≤ (a^l₀)⁻¹) :
    ∃ l : ℕ, l₀ ≤ l ∧ s ≤ (a^l)⁻¹ ∧ (a^l)⁻¹ < a*s := by
  have hap : 0 < a := zero_lt_one.trans ha
  have hsone : s ≤ 1 := hsmall.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ha.le))
  obtain ⟨l,hl₁,hl₂⟩ := exists_nat_pow_near_of_lt_one hs hsone
    (inv_pos.mpr hap) (inv_lt_one_of_one_lt₀ ha)
  have hl₀ : l₀ ≤ l := by
    by_contra hn
    have hle : l+1 ≤ l₀ := by omega
    have hh := pow_le_pow_of_le_one (inv_nonneg.mpr hap.le)
      (inv_lt_one_of_one_lt₀ ha).le hle
    rw [inv_pow,inv_pow] at hh
    rw [inv_pow] at hl₁
    exact (hl₁.trans_le (hsmall.trans hh)).false
  refine ⟨l,hl₀,by simpa only [inv_pow] using hl₂,?_⟩
  have hh := mul_lt_mul_of_pos_right hl₁ hap
  rw [pow_succ,inv_pow] at hh
  simpa only [mul_assoc,inv_mul_cancel₀ hap.ne',mul_one,mul_comm s a] using hh
lemma osc_sq_le_of_pairwise {Y : Type*} [TopologicalSpace Y]
    {f : Y → ℝ} (hf : Continuous f) {A : Set Y} (hA : IsCompact A)
    {E : ℝ} (hE : 0 ≤ E)
    (hpair : ∀ x ∈ A, ∀ y ∈ A, (f x-f y)^2 ≤ E) : (osc A f)^2 ≤ E := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa [osc] using hE
  obtain ⟨x,hx,heqx⟩ := (hA.image hf).sSup_mem (hne.image f)
  obtain ⟨y,hy,heqy⟩ := (hA.image hf).sInf_mem (hne.image f)
  simpa only [osc,← heqx,← heqy] using hpair x hx y hy
lemma compact_subtype_closedBall {X : Type*} [MetricSpace X] [CompactSpace X]
    {U : Set X} {o : X} {s : ℝ} (hsub : closedBall o s ⊆ U) :
    IsCompact (Subtype.val ⁻¹' closedBall o s : Set U) := by
  apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
  have he : Subtype.val '' (Subtype.val ⁻¹' closedBall o s : Set U) = closedBall o s := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z,hsub hz⟩,hz,rfl⟩
  rw [he]
  exact isCompact_closedBall o s
theorem annular_to_measure {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (U : Set X) (hU : IsOpen U)
    (f : ℕ → C(U,ℝ)) (u : C(U,ℝ)) (μ : ℕ → FiniteMeasure X) (ν : FiniteMeasure X)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (a L E : ℝ) (ha : 1 < a) (hL : 0 < L) (hE : 0 ≤ E)
    (hann : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ l₀ m₀ : ℕ,
      ∀ l, l₀ ≤ l → ∀ n, l+m₀ ≤ N n → ∀ o ∈ K, ∀ x y : U,
      dist x.val o ≤ (a^l)⁻¹/(2*L) → dist y.val o ≤ (a^l)⁻¹/(2*L) →
      (f n x-f n y)^2 ≤ E*(μ n {z | (a^l)⁻¹/4 ≤ dist z o ∧ dist z o ≤ 4*(a^l)⁻¹} : ℝ))
    (hf : Tendsto f atTop (𝓝 u)) (hμ : Tendsto μ atTop (𝓝 ν)) :
    ∀ K : Set X, IsCompact K → K ⊆ U → ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ o ∈ K,
        closedBall o s ⊆ U ∧
        (osc (Subtype.val ⁻¹' closedBall o s : Set U) u)^2 ≤
          E*(ν (closedBall o ((8*a*L)*s)) : ℝ) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  intro K hK hKU
  obtain ⟨l₀,m₀,hann⟩ := hann K hK hKU
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_thickening_subset_open hU hKU
  have hap : 0 < a := zero_lt_one.trans ha
  have hden : 0 < 2*L := by positivity
  let s₀ := min (δ/2) ((a^l₀)⁻¹/(2*L))
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  refine ⟨s₀,hs₀,fun s hs hss o ho => ?_⟩
  have hsδ : s < δ := lt_of_le_of_lt (hss.trans (min_le_left _ _)) (by linarith)
  have hB : closedBall o s ⊆ U := by
    intro z hz
    exact hδU (mem_thickening_iff.mpr ⟨o,ho,(mem_closedBall.mp hz).trans_lt hsδ⟩)
  have hsR : 2*L*s ≤ (a^l₀)⁻¹ := by
    have hh := (le_div_iff₀ hden).mp (hss.trans (min_le_right _ _))
    nlinarith
  obtain ⟨l,hl,hl₁,hl₂⟩ := inverse_geometric_near ha l₀ (mul_pos hden hs) hsR
  have hsinner : s ≤ (a^l)⁻¹/(2*L) := (le_div_iff₀ hden).mpr (by nlinarith [hl₁])
  have hA : IsCompact (Subtype.val ⁻¹' closedBall o s : Set U) := compact_subtype_closedBall hB
  refine ⟨hB,?_⟩
  apply oscillation_measure_limit hA isClosed_closedBall hf hμ hE
  filter_upwards [hN.eventually (eventually_ge_atTop (l+m₀))] with n hn
  apply osc_sq_le_of_pairwise (f n).continuous hA (mul_nonneg hE (NNReal.coe_nonneg _))
  intro x hx y hy
  have hh := hann l hl n hn o ho x y
    ((mem_closedBall.mp hx).trans hsinner) ((mem_closedBall.mp hy).trans hsinner)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hE
  exact_mod_cast (μ n).apply_mono (show
    {z | (a^l)⁻¹/4 ≤ dist z o ∧ dist z o ≤ 4*(a^l)⁻¹} ⊆
      closedBall o ((8*a*L)*s) from fun z hz =>
    mem_closedBall.mpr (hz.2.trans (by nlinarith [hl₂])))
end CannonMeasureOscillation
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.ScalarLimits.ReciprocalPowLog ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Set Filter Topology TopologicalSpace Metric
namespace CannonMeasureOscillation
open CannonScalarLimit Metric
lemma reciprocal_pow_log {a lam : ℝ} (ha : 1 < a) (hlam : 0 < lam) (l : ℕ) :
    ((a^l)⁻¹) ^ (Real.log lam / Real.log a) = (lam^l)⁻¹ := by
  have hap : 0 < a := zero_lt_one.trans ha
  have hlog : Real.log a ≠ 0 := (Real.log_pos ha).ne'
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos (inv_pos.mpr (pow_pos hap l)) _)
    (inv_pos.mpr (pow_pos hlam l))
  rw [Real.log_rpow (inv_pos.mpr (pow_pos hap l)),Real.log_inv,Real.log_inv,
    Real.log_pow,Real.log_pow]
  field_simp
theorem annular_to_holder {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (U : Set X) (hU : IsOpen U)
    (f : ℕ → C(U,ℝ)) (u : C(U,ℝ)) (μ : ℕ → FiniteMeasure X)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (a L E A lam : ℝ) (ha : 1 < a) (hL : 0 < L) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hlam : 1 < lam) (hmass : ∀ n, ((μ n).mass : ℝ) ≤ A)
    (hu : ∀ x, u x ∈ Icc (0:ℝ) 1)
    (hann : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ l₀ m₀ : ℕ,
      ∀ l, l₀ ≤ l → ∀ n, l+m₀ ≤ N n → ∀ o ∈ K, ∀ x y : U,
      dist x.val o ≤ (a^l)⁻¹/(2*L) → dist y.val o ≤ (a^l)⁻¹/(2*L) →
      (f n x-f n y)^2 ≤ (E/(lam^l))*(μ n {z | (a^l)⁻¹/4 ≤ dist z o ∧ dist z o ≤ 4*(a^l)⁻¹} : ℝ))
    (hf : Tendsto f atTop (𝓝 u)) :
    0 < Real.log lam/(2*Real.log a) ∧
      ∀ K : Set X, IsCompact K → K ⊆ U → ∃ D : ℝ, 0 ≤ D ∧
        ∀ x y : U, x.val ∈ K → y.val ∈ K →
          |u x-u y| ≤ D*(dist x y)^(Real.log lam/(2*Real.log a)) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let α := Real.log lam/(2*Real.log a)
  have hα : 0 < α := div_pos (Real.log_pos hlam) (mul_pos (by norm_num) (Real.log_pos ha))
  refine ⟨hα,fun K hK hKU => ?_⟩
  obtain ⟨l₀,m₀,hann⟩ := hann K hK hKU
  have hap : 0 < a := zero_lt_one.trans ha
  have hlamp : 0 < lam := zero_lt_one.trans hlam
  have hden : 0 < 2*L := by positivity
  let s₀ := (a^l₀)⁻¹/(2*L)
  have hs₀ : 0 < s₀ := by positivity
  let D₀ := Real.sqrt (E*A)*(a*(2*L))^α
  have hD₀ : 0 ≤ D₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨max D₀ (s₀^α)⁻¹,le_trans hD₀ (le_max_left _ _),fun x y hx _hy => ?_⟩
  by_cases hxy : x = y
  · subst y
    simp only [sub_self,abs_zero,dist_self]
    positivity
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  by_cases hsmall : dist x y ≤ s₀
  · obtain ⟨l,hl,hl₁,hl₂⟩ := inverse_geometric_near ha l₀ (mul_pos hden hdist)
      (by simpa only [mul_comm] using (le_div_iff₀ hden).mp hsmall)
    have hinner : dist x y ≤ (a^l)⁻¹/(2*L) := (le_div_iff₀ hden).mpr (by simpa only [mul_comm] using hl₁)
    have hpair : (u x-u y)^2 ≤ (E/(lam^l))*A := by
      apply le_of_tendsto ((continuous_eval_const x).tendsto u |>.comp hf |>.sub
        ((continuous_eval_const y).tendsto u |>.comp hf) |>.pow 2)
      filter_upwards [hN.eventually (eventually_ge_atTop (l+m₀))] with n hn
      apply (hann l hl n hn x.val hx x y (by simp; positivity)
        (by simpa only [Subtype.dist_eq,dist_comm] using hinner)).trans
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hE (pow_nonneg hlamp.le l))
      exact (show (μ n _ : ℝ) ≤ ((μ n).mass : ℝ) by exact_mod_cast (μ n).apply_le_mass _).trans
        (hmass n)
    have hid : ((a^l)⁻¹)^α * ((a^l)⁻¹)^α = (lam^l)⁻¹ := by
      rw [← Real.rpow_add (inv_pos.mpr (pow_pos hap l))]
      convert reciprocal_pow_log ha hlamp l using 1
      dsimp [α]
      field_simp
      ring_nf
    have hsq : (Real.sqrt (E*A)*((a^l)⁻¹)^α)^2 = (E/(lam^l))*A := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg hE hA),pow_two,hid]
      ring
    have hnear : |u x-u y| ≤ Real.sqrt (E*A)*((a^l)⁻¹)^α := by
      have hnn : 0 ≤ Real.sqrt (E*A)*((a^l)⁻¹)^α := by positivity
      have habs : |u x-u y|^2 = (u x-u y)^2 := sq_abs _
      nlinarith
    have hrpow := Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg hap.le l)) hl₂.le hα.le
    have hround : Real.sqrt (E*A)*((a^l)⁻¹)^α ≤ D₀*(dist x y)^α := by
      apply (mul_le_mul_of_nonneg_left hrpow (Real.sqrt_nonneg _)).trans_eq
      dsimp [D₀]
      rw [show a*(2*L*dist x y) = (a*(2*L))*dist x y by ring,
        Real.mul_rpow (by positivity) hdist.le]
      ring
    exact (hnear.trans hround).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hdist.le _))
  · have hpow : s₀^α ≤ (dist x y)^α := Real.rpow_le_rpow hs₀.le (le_of_not_ge hsmall) hα.le
    have hone : 1 ≤ (s₀^α)⁻¹*(dist x y)^α := by
      have hp : 0 < s₀^α := Real.rpow_pos_of_pos hs₀ _
      calc
        1 = (s₀^α)⁻¹*s₀^α := (inv_mul_cancel₀ hp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp.le)
    have hunit : |u x-u y| ≤ 1 := abs_le.mpr ⟨by linarith [(hu x).1,(hu y).2],by linarith [(hu x).2,(hu y).1]⟩
    exact hunit.trans (hone.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hdist.le _)))
end CannonMeasureOscillation
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.GeometricLimitMeasureHolder ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Set Filter Topology TopologicalSpace Metric
namespace CannonApprox
open CannonGrid CannonChart CannonCharts CannonScales CannonPacking CannonAnnular
open Set Metric Filter Topology MeasureTheory
theorem geometric_limit_measure_holder {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : X ≃ₜ SphereTwo) (d : ℝ) (hd : 0 < d) (hdia : d < diam (univ : Set X))
    (a : ℝ) (ha : 1 < a) (Q : ℕ) (CP C c L : ℝ)
    (hpack : PolynomialPacking (X := X) Q CP) (hCP : 0 ≤ CP)
    (hC : 0 ≤ C) (hc : 0 < c) (hL : 1 ≤ L) (hdc : d ≤ c)
    (hpaths : ∀ (o u v : X) (s : ℝ), 0 < s → dist o u ≤ s → dist o v ≤ s →
      JoinedIn {z | dist o z < L*s} u v)
    (hexp : ∀ (o : X) (l : ℕ), ∃ h : X → X, Continuous h ∧
      ∀ u v, dist u o ≤ 3*(a^l)⁻¹ → dist v o ≤ 3*(a^l)⁻¹ →
        dist (h u) (h v) ≤ C/(a^l)⁻¹*dist u v ∧
        c/(a^l)⁻¹*dist u v ≤ dist (h u) (h v))
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (p : ∀ n, ι n → X)
    (hpsep : ∀ n i j, i ≠ j → (a^n)⁻¹ ≤ dist (p n i) (p n j))
    (hpnet : ∀ n x, ∃ i, dist (p n i) x ≤ (a^n)⁻¹)
    (e : Square → X) (he : IsEmbedding e) (N : ℕ → ℕ)
    (ρ : ∀ n, ι (N n) → ℝ) (hρ : ∀ n i, 0 ≤ ρ n i)
    (hadm : ∀ n, Admissible (fun i => e ⁻¹' ball (p (N n) i) (2*(a^(N n))⁻¹)) (ρ n))
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n)
    (hmesh : ∀ n z, ∀ i : Index (3*m n), weight (3*m n) z i ≠ 0 →
      dist (e z) (e (vertex (3*m n) (by have := hm n; omega) i)) < (a^(N n))⁻¹)
    (lam : ℝ) (hlam : 1 ≤ lam)
    (hrecord : ∀ n l, l ≤ N n →
      CannonCells.modulus (fun i => ball (p (N n-l) i) (2*(a^(N n-l))⁻¹)) (largeFamily d) ≤
      (lam^l)⁻¹*CannonCells.modulus (fun i => ball (p (N n) i) (2*(a^(N n))⁻¹)) (largeFamily d))
    (hN : StrictMono N) (A : ℝ) (hA : 0 ≤ A)
    (henergy : ∀ n, (∑ i, (ρ n i)^2) ≤ A /
      CannonCells.modulus (fun i => ball (p (N n) i) (2*(a^(N n))⁻¹)) (largeFamily d))
    (u : C(interior (range e),ℝ)) (ν : FiniteMeasure X)
    (hu : ∀ x, u x ∈ Icc (0:ℝ) 1)
    (hf : Tendsto (fun n => interiorScalar e he (p (N n)) ((a^(N n))⁻¹)
      (ρ n) (hρ n) (hadm n) (m n) (hm n)) atTop (𝓝 u))
    (hμ : Tendsto (fun n => CannonAtomic.atomic (p (N n)) (ρ n)
      (CannonCells.modulus (fun i => ball (p (N n) i) (2*(a^(N n))⁻¹)) (largeFamily d))
      (by apply Real.sInf_nonneg; rintro t ⟨w,_,rfl⟩; exact sq_nonneg _)) atTop (𝓝 ν)) :
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ K : Set X, IsCompact K → K ⊆ interior (range e) → ∃ s₀ : ℝ, 0 < s₀ ∧
        ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ o ∈ K,
          closedBall o s ⊆ interior (range e) ∧
          (CannonScalarLimit.osc (Subtype.val ⁻¹' closedBall o s : Set (interior (range e))) u)^2 ≤
            E*(ν (closedBall o ((8*a*L)*s)) : ℝ)) ∧
      (1 < lam → 0 < Real.log lam/(2*Real.log a) ∧
        ∀ K : Set X, IsCompact K → K ⊆ interior (range e) → ∃ D : ℝ, 0 ≤ D ∧
          ∀ x y : interior (range e), x.val ∈ K → y.val ∈ K →
            |u x-u y| ≤ D*(dist x y)^(Real.log lam/(2*Real.log a))) := by
  classical
  let M := fun n => CannonCells.modulus (fun i => ball (p n i) (2*(a^n)⁻¹)) (largeFamily d)
  have hM (n : ℕ) : 0 < M n := (sphere_macro_modulus_minimum φ d hd hdia (p n)
    ((a^n)⁻¹) (fun z => by
      obtain ⟨i,hi⟩ := hpnet n z
      refine ⟨i,?_⟩
      rw [mem_ball,dist_comm]
      exact hi.trans_lt (by
        have := inv_pos.mpr (pow_pos (zero_lt_one.trans ha) n)
        linarith))).1
  let μ := fun n => CannonAtomic.atomic (p (N n)) (ρ n) (M (N n)) (hM (N n)).le
  have hmass (n : ℕ) : ((μ n).mass : ℝ) ≤ A :=
    CannonAtomic.mass_bound (p (N n)) (ρ n) (M (N n)) (hM (N n)) A (henergy n)
  obtain ⟨E,hE,hann⟩ := geometric_record_annuli φ d hd hdia a ha Q CP C c L
    hpack hCP hC hc hL hdc hpaths hexp ι p hpsep hpnet e he N ρ hρ hadm m hm hmesh
    lam hlam hrecord
  refine ⟨E,hE,?_,?_⟩
  · apply CannonMeasureOscillation.annular_to_measure (interior (range e)) isOpen_interior
      _ u μ ν N hN.tendsto_atTop a L E ha (zero_lt_one.trans_le hL) hE _ hf hμ
    intro K hK hKU
    obtain ⟨l₀,m₀,hann⟩ := hann K hK hKU
    refine ⟨l₀,m₀,fun l hl n hn o ho x y hx hy => (hann l hl n hn o ho x y hx hy).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (NNReal.coe_nonneg _)
    exact div_le_self hE (one_le_pow₀ hlam)
  · intro hlamp
    exact CannonMeasureOscillation.annular_to_holder (interior (range e)) isOpen_interior
      _ u μ N hN.tendsto_atTop a L E A lam ha (zero_lt_one.trans_le hL) hE hA
      hlamp hmass hu hann hf
end CannonApprox
open scoped NNReal ENNReal
open Set Metric
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryBasedRay ===
section
section
section
section
noncomputable section
section
section
section
section
section
open Set Topology
open Set Topology Filter Metric unitInterval
open scoped InnerProductSpace
open Set Metric Topology
open Set Topology unitInterval
open scoped BigOperators
open Set unitInterval
open Set MeasureTheory
open Set Filter Metric Topology
open Set Filter Topology
open Set Filter MeasureTheory Topology
open Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal
open Set Metric
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification Set Metric Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance boundaryBasedRaySetoid : Setoid (BasedRay D) := raySetoid D
public def boundaryBasedRay (x : Boundary D) : BasedRay D := Classical.choose (Quotient.exists_rep x)
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma boundaryBasedRay_rep (x : Boundary D) : Quotient.mk' (boundaryBasedRay D x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)
public def boundaryExpansion (x : Boundary D) (k : ℕ) : Boundary D ≃ₜ Boundary D :=
  boundaryHomeomorph D ⟨δ,hδ⟩ ((boundaryBasedRay D x).val k)⁻¹
lemma boundaryExpansion_formula (x : Boundary D) (k : ℕ) :
    let _ := visualMetricSpace D hδ
    Expansion (boundaryExpansion D hδ x k) x ((Real.exp (2*visualExponent δ)^k)⁻¹)
      (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))
      (8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  have hscale : (Real.exp (2*visualExponent δ)^k)⁻¹ = visualScale δ k := by
    rw [visualScale_eq_pow,Real.exp_neg,inv_pow]
  rw [hscale]
  intro y z
  have hh := visual_expansion_ray D hδ (boundaryBasedRay D x) k y z
  rw [boundaryBasedRay_rep D x] at hh
  have heq (z : Boundary D) : (boundaryExpansion D hδ x k) z =
      boundaryTranslate D ⟨δ,hδ⟩ ((boundaryBasedRay D x).val k)⁻¹ z := rfl
  rw [heq y,heq z]
  exact ⟨hh.1,by simpa only [mul_assoc] using hh.2⟩
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual CannonMagnification Set Metric Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
lemma boundary_smallball_expansion :
    let _ := visualMetricSpace D hδ
    let a := Real.exp (2*visualExponent δ)
    let CE := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
    let LE := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
    ∀ o : Boundary D, ∀ l : ℕ, ∃ h : Boundary D → Boundary D, Continuous h ∧
      ∀ u v, dist u o ≤ 3*(a^l)⁻¹ → dist v o ≤ 3*(a^l)⁻¹ →
        dist (h u) (h v) ≤ CE/(a^l)⁻¹*dist u v ∧
        (1/(LE*3^2))/(a^l)⁻¹*dist u v ≤ dist (h u) (h v) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  intro o l
  refine ⟨boundaryExpansion D hδ o l,(boundaryExpansion D hδ o l).continuous,?_⟩
  intro u v hu hv
  apply expansion_ball_bounds (boundaryExpansion D hδ o l) o _ _ _ 3
    (by positivity) (by positivity) (by norm_num) (boundaryExpansion_formula D hδ o l) u v hu hv
end CannonRelease
end
end
end
end
end
end
end
end
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m26 : Prop := ∀ (x y : ℝ), OAI.CannonGrid.hat x y = OAI.CannonGrid.hat y x
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m26
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → OAI.CD_SM.m24 → OAI.CD_SM.m25 → OAI.CD_SM.m26 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
