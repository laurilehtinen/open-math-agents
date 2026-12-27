import OMAReductions.R_arxiv_2409_19103_R2_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
-- === MOD: Schoenflies.PolyArcRealize ===
section
open Metric Set unitInterval
namespace Schoenflies
open Plane
theorem exists_injective_extend {N : ℕ} (v : ℕ → Plane)
    (hv : ∀ i < N, ∀ j < N, v i = v j → i = j) :
    ∃ w : ℕ → Plane, Function.Injective w ∧ ∀ k < N, w k = v k := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k < N, v k 0 ≤ M := by
    obtain ⟨M, hM⟩ := ((Set.finite_lt_nat N).image fun k => v k 0).bddAbove
    exact ⟨M, fun k hk => hM ⟨k, hk, rfl⟩⟩
  refine ⟨fun k => if k < N then v k else Plane.mk (M + 1 + k) 0, ?_, fun k hk => by simp [hk]⟩
  intro k l hkl
  dsimp only at hkl
  by_cases hk : k < N <;> by_cases hl : l < N
  · rw [if_pos hk, if_pos hl] at hkl
    exact hv k hk l hl hkl
  ·
    exfalso
    rw [if_pos hk, if_neg hl] at hkl
    have h1 : v k 0 = M + 1 + (l : ℝ) := by rw [hkl]; exact Plane.mk_zero _ _
    have h2 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have h3 := hM k hk
    linarith
  · exfalso
    rw [if_neg hk, if_pos hl] at hkl
    have h1 : v l 0 = M + 1 + (k : ℝ) := by rw [← hkl]; exact Plane.mk_zero _ _
    have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h3 := hM l hl
    linarith
  · rw [if_neg hk, if_neg hl] at hkl
    have h1 : M + 1 + (k : ℝ) = M + 1 + (l : ℝ) := by
      rw [← Plane.mk_zero (M + 1 + (k : ℝ)) 0, hkl]; exact Plane.mk_zero _ _
    exact_mod_cast (by linarith : (k : ℝ) = (l : ℝ))
section SkipIdx
variable {i k : ℕ}
public def skipIdx (i k : ℕ) : ℕ := if k ≤ i then k else k + 1
theorem skipIdx_of_le (h : k ≤ i) : skipIdx i k = k := if_pos h
theorem skipIdx_of_lt (h : i < k) : skipIdx i k = k + 1 := if_neg (by omega)
theorem skipIdx_injective (i : ℕ) : Function.Injective (skipIdx i) := by
  intro k l h
  simp only [skipIdx] at h
  split_ifs at h <;> omega
theorem skipIdx_succ (h : k ≠ i) : skipIdx i (k + 1) = skipIdx i k + 1 := by
  simp only [skipIdx]
  split_ifs <;> omega
theorem skipIdx_ne_left (h : k ≠ i) : skipIdx i k ≠ i := by
  simp only [skipIdx]; split_ifs <;> omega
theorem skipIdx_ne_right (i k : ℕ) : skipIdx i k ≠ i + 1 := by
  simp only [skipIdx]; split_ifs <;> omega
end SkipIdx
public structure PreArc (n : ℕ) where
  vertex : ℕ → Plane
  vertex_inj : Function.Injective vertex
  edges_meet : ∀ i ≤ n, ∀ j ≤ n, i ≠ j →
    segment ℝ (vertex i) (vertex (i + 1)) ∩ segment ℝ (vertex j) (vertex (j + 1)) ⊆
      {vertex i, vertex (i + 1)}
namespace PreArc
variable {n i j k : ℕ}
public def edge (A : PreArc n) (i : ℕ) : Set Plane := segment ℝ (A.vertex i) (A.vertex (i + 1))
public def carrier (A : PreArc n) : Set Plane := ⋃ i, ⋃ (_ : i ≤ n), A.edge i
variable {A : PreArc n}
theorem mem_carrier_iff {x : Plane} : x ∈ A.carrier ↔ ∃ i ≤ n, x ∈ A.edge i := mem_iUnion_le_nat
theorem edge_subset_carrier (hi : i ≤ n) : A.edge i ⊆ A.carrier :=
  fun _ hx => mem_carrier_iff.2 ⟨i, hi, hx⟩
theorem vertex_ne : A.vertex i ≠ A.vertex (i + 1) := fun h => by
  have := A.vertex_inj h; omega
theorem edge_union_of_det_eq_zero (A : PreArc n) (hi : i < n)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    segment ℝ (A.vertex i) (A.vertex (i + 1 + 1)) = A.edge i ∪ A.edge (i + 1) :=
  segment_split (openSegment_subset_segment ℝ _ _
    (PrePolygon.mem_openSegment_of_det_eq_zero' vertex_ne
      (fun h => by have := A.vertex_inj h; omega)
      (A.edges_meet i (by omega) (i + 1) (by omega) (by omega)) hdet))
theorem vertex_notMem_edge (A : PreArc n) (hi : i < n) (hk : k ≤ n) (hk1 : k ≠ i)
    (hk2 : k ≠ i + 1) : A.vertex (i + 1) ∉ A.edge k := by
  intro hmem
  have h := A.edges_meet k hk i (by omega) hk1 ⟨hmem, right_mem_segment ℝ _ _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h <;> exact absurd (A.vertex_inj h) (by omega)
theorem skip_edges_meet (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    ∀ j ≤ n, ∀ k ≤ n, j ≠ k →
      segment ℝ (A.vertex (skipIdx i j)) (A.vertex (skipIdx i (j + 1))) ∩
          segment ℝ (A.vertex (skipIdx i k)) (A.vertex (skipIdx i (k + 1))) ⊆
        {A.vertex (skipIdx i j), A.vertex (skipIdx i (j + 1))} := by
  have hplain : ∀ l, l ≠ i →
      segment ℝ (A.vertex (skipIdx i l)) (A.vertex (skipIdx i (l + 1))) = A.edge (skipIdx i l) :=
    fun l hl => by rw [skipIdx_succ hl]; rfl
  have hmerge : segment ℝ (A.vertex (skipIdx i i)) (A.vertex (skipIdx i (i + 1)))
      = A.edge i ∪ A.edge (i + 1) := by
    rw [skipIdx_of_le (le_refl i), skipIdx_of_lt (Nat.lt_succ_self i)]
    exact A.edge_union_of_det_eq_zero hi hdet
  have hle : ∀ l ≤ n, skipIdx i l ≤ n + 1 := by
    intro l hl; simp only [skipIdx]; split_ifs <;> omega
  intro j hj k hk hjk z hz
  by_cases hji : i = j
  ·
    subst hji
    have hk1 : skipIdx i k ≠ i := skipIdx_ne_left (Ne.symm hjk)
    have hk2 : skipIdx i k ≠ i + 1 := skipIdx_ne_right i k
    rw [skipIdx_of_le (le_refl i), skipIdx_of_lt (Nat.lt_succ_self i)]
    have hzk : z ∈ A.edge (skipIdx i k) := by
      rw [← hplain k (Ne.symm hjk)]; exact hz.2
    have hzj : z ∈ A.edge i ∪ A.edge (i + 1) := hmerge ▸ hz.1
    rcases hzj with hzj | hzj
    · have h := A.edges_meet i (by omega) (skipIdx i k) (hle k hk) (Ne.symm hk1) ⟨hzj, hzk⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact absurd (h ▸ hzk) (A.vertex_notMem_edge hi (hle k hk) hk1 hk2)
    · have h := A.edges_meet (i + 1) (by omega) (skipIdx i k) (hle k hk)
        (fun he => hk2 he.symm) ⟨hzj, hzk⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      rcases h with h | h
      · exact absurd (h ▸ hzk) (A.vertex_notMem_edge hi (hle k hk) hk1 hk2)
      · exact Or.inr h
  ·
    have hji' : j ≠ i := fun he => hji he.symm
    rw [skipIdx_succ hji']
    have hzj : z ∈ A.edge (skipIdx i j) := (hplain j hji') ▸ hz.1
    by_cases hki : i = k
    · subst hki
      have hj1 : skipIdx i j ≠ i := skipIdx_ne_left hji'
      have hj2 : skipIdx i j ≠ i + 1 := skipIdx_ne_right i j
      rcases (hmerge ▸ hz.2 : z ∈ A.edge i ∪ A.edge (i + 1)) with hzk | hzk
      · exact A.edges_meet (skipIdx i j) (hle j hj) i (by omega) hj1 ⟨hzj, hzk⟩
      · exact A.edges_meet (skipIdx i j) (hle j hj) (i + 1) (by omega) hj2 ⟨hzj, hzk⟩
    · have hki' : k ≠ i := fun he => hki he.symm
      have hzk : z ∈ A.edge (skipIdx i k) := (hplain k hki') ▸ hz.2
      exact A.edges_meet (skipIdx i j) (hle j hj) (skipIdx i k) (hle k hk)
        (fun he => hjk (skipIdx_injective i he)) ⟨hzj, hzk⟩
public def deleteVertex (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    PreArc n where
  vertex k := A.vertex (skipIdx i k)
  vertex_inj := A.vertex_inj.comp (skipIdx_injective i)
  edges_meet := A.skip_edges_meet hi hdet
@[simp] theorem deleteVertex_vertex (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0)
    (k : ℕ) : (A.deleteVertex hi hdet).vertex k = A.vertex (skipIdx i k) := rfl
theorem deleteVertex_vertex_zero (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    (A.deleteVertex hi hdet).vertex 0 = A.vertex 0 := by
  rw [deleteVertex_vertex, skipIdx_of_le (Nat.zero_le i)]
theorem deleteVertex_vertex_last (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    (A.deleteVertex hi hdet).vertex (n + 1) = A.vertex (n + 1 + 1) := by
  rw [deleteVertex_vertex, skipIdx_of_lt (by omega)]
theorem carrier_deleteVertex (A : PreArc (n + 1)) (hi : i < n + 1)
    (hdet : det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 1 + 1) - A.vertex (i + 1)) = 0) :
    (A.deleteVertex hi hdet).carrier = A.carrier := by
  have hplain : ∀ l, l ≠ i → (A.deleteVertex hi hdet).edge l = A.edge (skipIdx i l) :=
    fun l hl => by rw [edge, deleteVertex_vertex, deleteVertex_vertex, skipIdx_succ hl]; rfl
  have hmerge : (A.deleteVertex hi hdet).edge i = A.edge i ∪ A.edge (i + 1) := by
    rw [edge, deleteVertex_vertex, deleteVertex_vertex, skipIdx_of_le (le_refl i),
      skipIdx_of_lt (Nat.lt_succ_self i)]
    exact A.edge_union_of_det_eq_zero hi hdet
  refine Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨l, hl, hzl⟩ := mem_carrier_iff.1 hz
    by_cases hli : l = i
    · subst hli
      rcases (hmerge ▸ hzl : z ∈ A.edge l ∪ A.edge (l + 1)) with h | h
      exacts [edge_subset_carrier (by omega) h, edge_subset_carrier (by omega) h]
    · refine edge_subset_carrier (show skipIdx i l ≤ n + 1 by simp only [skipIdx]; split_ifs <;>
        omega) ((hplain l hli) ▸ hzl)
  · obtain ⟨l, hl, hzl⟩ := mem_carrier_iff.1 hz
    rcases Nat.lt_trichotomy l i with hlt | heq | hgt
    · refine mem_carrier_iff.2 ⟨l, by omega, ?_⟩
      rw [hplain l (by omega), skipIdx_of_le (by omega)]
      exact hzl
    · exact mem_carrier_iff.2 ⟨i, by omega, hmerge ▸ Or.inl (heq ▸ hzl)⟩
    · rcases Nat.lt_or_ge (i + 1) l with hlt' | hle'
      · refine mem_carrier_iff.2 ⟨l - 1, by omega, ?_⟩
        rw [hplain (l - 1) (by omega), skipIdx_of_lt (by omega), show l - 1 + 1 = l by omega]
        exact hzl
      · exact mem_carrier_iff.2 ⟨i, by omega, hmerge ▸ Or.inr (show l = i + 1 by omega ▸ hzl)⟩
theorem exists_polyArc : ∀ (n : ℕ) (A : PreArc n), ∃ (m : ℕ) (B : PolyArc m),
    B.carrier = A.carrier ∧ B.vertex 0 = A.vertex 0 ∧ B.vertex (m + 1) = A.vertex (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro A
      exact ⟨0, ⟨A.vertex, A.vertex_inj, A.edges_meet, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
        rfl, rfl, rfl⟩
  | succ n ih =>
      intro A
      by_cases hc : ∀ i < n + 1,
          det (A.vertex i - A.vertex (i + 1)) (A.vertex (i + 2) - A.vertex (i + 1)) ≠ 0
      · exact ⟨n + 1, ⟨A.vertex, A.vertex_inj, A.edges_meet, hc⟩, rfl, rfl, rfl⟩
      · push Not at hc
        obtain ⟨i, hi, hdet⟩ := hc
        obtain ⟨m, B, hcar, h0, hlast⟩ := ih (A.deleteVertex hi hdet)
        exact ⟨m, B, by rw [hcar, carrier_deleteVertex],
          by rw [h0, deleteVertex_vertex_zero], by rw [hlast, deleteVertex_vertex_last]⟩
end PreArc
theorem exists_preArc_of_isArcBetween {P : Set Plane} {a b : Plane}
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) :
    ∃ (n : ℕ) (A : PreArc n), A.carrier = P ∧ A.vertex 0 = a ∧ A.vertex (n + 1) = b := by
  classical
  obtain ⟨f, hcont, hinj, hfP, hf0, hf1⟩ := hP
  have hIco : ∀ s ∈ Ico (0 : ℝ) 1, s ∈ I := fun s hs => ⟨hs.1, hs.2.le⟩
  have hmemP : ∀ s ∈ I, f s ∈ P := fun s hs => hfP ▸ ⟨s, hs, rfl⟩
  have haP : a ∈ P := by rw [← hf0]; exact hmemP 0 zero_mem_I
  have hbP : b ∈ P := by rw [← hf1]; exact hmemP 1 one_mem_I
  have hab : a ≠ b := by
    rw [← hf0, ← hf1]
    exact fun he => absurd (hinj zero_mem_I one_mem_I he) (by norm_num)
  obtain ⟨Q, hQ, hextra⟩ := exists_isClean hpoly haP hbP hab [a, b]
  obtain ⟨Ra, hRa, hRaend⟩ := hextra a (by simp) haP
  obtain ⟨Rb, hRb, hRbend⟩ := hextra b (by simp) hbP
  have h0V : f 0 ∈ endSet Q := by rw [hf0]; exact ⟨Ra, hRa, hRaend⟩
  have h1V : f 1 ∈ endSet Q := by rw [hf1]; exact ⟨Rb, hRb, hRbend⟩
  have hsurj : ∀ z ∈ P \ endSet Q, ∃ s ∈ Ico (0 : ℝ) 1, f s = z := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ I, f s = z := by rw [← hfP] at hz; exact hz.1
    refine ⟨s, ⟨hs.1, ?_⟩, rfl⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact absurd h1V hz.2
    · exact hlt
  have hTfin : {t : ℝ | t ∈ Ico (0 : ℝ) 1 ∧ f t ∈ endSet Q}.Finite := by
    refine Set.Finite.of_finite_image (f := f) ((finite_endSet Q).subset ?_)
      (hinj.mono fun t ht => hIco t ht.1)
    rintro x ⟨t, ht, rfl⟩
    exact ht.2
  obtain ⟨n, hcard⟩ : ∃ n, hTfin.toFinset.card = n := ⟨_, rfl⟩
  set TF : Finset ℝ := hTfin.toFinset with hTFdef
  have hmemTF : ∀ t : ℝ, t ∈ TF ↔ (t ∈ Ico (0 : ℝ) 1 ∧ f t ∈ endSet Q) := by
    intro t; rw [hTFdef, Set.Finite.mem_toFinset]; exact Iff.rfl
  have hTle : ∀ s ∈ TF, s ∈ Ico (0 : ℝ) 1 := fun s hs => ((hmemTF s).1 hs).1
  have h0TF : (0 : ℝ) ∈ TF := (hmemTF 0).2 ⟨⟨le_refl 0, by norm_num⟩, h0V⟩
  set tp : Fin n → ℝ := par TF hcard with htp
  set nx : Fin n → ℝ := parNext TF hcard with hnx
  have htpV : ∀ i : Fin n, f (tp i) ∈ endSet Q := fun i =>
    ((hmemTF _).1 (par_mem hcard i)).2
  have hnxV : ∀ i : Fin n, f (nx i) ∈ endSet Q := by
    intro i
    rw [hnx, parNext]
    split_ifs with hi
    · exact ((hmemTF _).1 (Finset.orderEmbOfFin_mem _ _ _)).2
    · exact h1V
  have hlt : ∀ i : Fin n, tp i < nx i := fun i => par_lt_parNext hcard hTle i
  have hIcc : ∀ i : Fin n, Icc (tp i) (nx i) ⊆ I := fun i => gapClosure_subset_I hcard hTle i
  have hIoo : ∀ i : Fin n, Ioo (tp i) (nx i) ⊆ Ico (0 : ℝ) 1 := fun i =>
    gap_subset_Ico hcard hTle i
  set G : Fin n → Set Plane := fun i => f '' Ioo (tp i) (nx i) with hG
  set Z : Fin n → Set Plane := fun i => f '' Icc (tp i) (nx i) with hZ
  have hGne : ∀ i, (G i).Nonempty := fun i => ((Set.nonempty_Ioo.2 (hlt i)).image f)
  have hGconn : ∀ i, IsPreconnected (G i) := fun i =>
    isPreconnected_Ioo.image f (hcont.mono (fun s hs => hIcc i (Ioo_subset_Icc_self hs)))
  have hGdiff : ∀ i, G i ⊆ P \ endSet Q := by
    rintro i z ⟨s, hs, rfl⟩
    refine ⟨hmemP s (hIcc i (Ioo_subset_Icc_self hs)), fun hzV => ?_⟩
    exact notMem_of_mem_gap hcard hs ((hmemTF s).2 ⟨hIoo i hs, hzV⟩)
  have hZcompact : ∀ i, IsCompact (Z i) := fun i =>
    isCompact_image_of_subset_I hcont (hIcc i) isClosed_Icc
  have hZeq : ∀ i, Z i = G i ∪ {f (tp i), f (nx i)} := by
    intro i
    simp only [hZ, hG]
    rw [Icc_eq_Ioo_union_ends (hlt i).le, Set.image_union, Set.image_pair]
  have hZdiff : ∀ i, Z i ∩ (P \ endSet Q) = G i := by
    intro i
    refine Set.Subset.antisymm ?_ (fun z hz => ⟨(hZeq i) ▸ Or.inl hz, hGdiff i hz⟩)
    rintro z ⟨hzZ, hzC, hzV⟩
    rcases (hZeq i) ▸ hzZ with hz | hz
    · exact hz
    · rcases hz with rfl | rfl
      exacts [absurd (htpV i) hzV, absurd (hnxV i) hzV]
  have hGdisj : ∀ i j : Fin n, i ≠ j → G i ∩ G j = ∅ := by
    intro i j hij
    refine Set.eq_empty_of_forall_notMem ?_
    rintro z ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
    have := hinj (hIco _ (hIoo j ht)) (hIco _ (hIoo i hs)) hts
    exact Set.disjoint_left.1 (gap_disjoint hcard hij) hs (this ▸ ht)
  have hcov : (⋃ i, G i) = P \ endSet Q := by
    refine Set.Subset.antisymm (Set.iUnion_subset hGdiff) (fun z hz => ?_)
    obtain ⟨s, hs, rfl⟩ := hsurj z hz
    obtain ⟨i, hi⟩ := exists_mem_gap hcard hTle h0TF hs
      (fun hsT => hz.2 ((hmemTF s).1 hsT).2)
    exact Set.mem_iUnion.2 ⟨i, ⟨s, hi, rfl⟩⟩
  have hchoose : ∀ i, ∃ R ∈ Q, G i ⊆ R.interior := fun i =>
    hQ.preconnected_subset_interior (hGconn i) (hGne i) (hGdiff i)
  choose pc hpcQ hpcsub using hchoose
  have hpceq : ∀ i, (pc i).interior = G i := by
    intro i
    refine Set.Subset.antisymm ?_ (hpcsub i)
    set W : Set Plane := ⋃ j ∈ ({i}ᶜ : Set (Fin n)), Z j with hW
    have hWclosed : IsClosed W :=
      Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ => (hZcompact j).isClosed
    have hAdiff : (pc i).interior ⊆ P \ endSet Q := by
      rw [hQ.diff_endSet_eq]
      exact fun z hz => Set.mem_iUnion₂.2 ⟨pc i, hpcQ i, hz⟩
    have hAZ : (pc i).interior ⊆ Z i ∪ W := by
      intro z hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov.symm ▸ hAdiff hz)
      by_cases hji : j = i
      · exact Or.inl ((hZeq i) ▸ Or.inl (hji ▸ hj))
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, (hZeq j) ▸ Or.inl hj⟩)
    have hGW : ∀ z ∈ G i, z ∉ W := by
      intro z hz hzW
      obtain ⟨j, hji, hzj⟩ := Set.mem_iUnion₂.1 hzW
      have : z ∈ G j := (hZdiff j) ▸ ⟨hzj, hGdiff i hz⟩
      exact Set.eq_empty_iff_forall_notMem.1 (hGdisj i j (Ne.symm hji)) z ⟨hz, this⟩
    have hcover2 : (pc i).interior ⊆ Wᶜ ∪ (Z i)ᶜ := by
      intro z hz
      by_cases hzW : z ∈ W
      · exact Or.inr fun hzZ => hGW z ((hZdiff i) ▸ ⟨hzZ, hAdiff hz⟩) hzW
      · exact Or.inl hzW
    have hnone : ¬ ((pc i).interior ∩ (Wᶜ ∩ (Z i)ᶜ)).Nonempty := by
      rintro ⟨z, hz, hzW, hzZ⟩
      rcases hAZ hz with h | h
      exacts [hzZ h, hzW h]
    have hconv : IsPreconnected ((pc i).interior) := (convex_openSegment _ _).isPreconnected
    obtain ⟨z₀, hz₀⟩ := hGne i
    have hAu : ((pc i).interior ∩ Wᶜ).Nonempty := ⟨z₀, hpcsub i hz₀, hGW z₀ hz₀⟩
    have hnotv : ¬ ((pc i).interior ∩ (Z i)ᶜ).Nonempty := fun hv =>
      hnone (hconv _ _ hWclosed.isOpen_compl (hZcompact i).isClosed.isOpen_compl hcover2 hAu hv)
    intro z hz
    have hzZ : z ∈ Z i := by
      by_contra hzZ
      exact hnotv ⟨z, hz, hzZ⟩
    exact (hZdiff i) ▸ ⟨hzZ, hAdiff hz⟩
  have hpcinj : Function.Injective pc := by
    intro i j hij
    by_contra hne'
    obtain ⟨z, hz⟩ := hGne i
    have hzj : z ∈ G j := by rw [← hpceq j, ← hij, hpceq i]; exact hz
    exact Set.eq_empty_iff_forall_notMem.1 (hGdisj i j hne') z ⟨hz, hzj⟩
  have hpcsurj : ∀ R ∈ Q, ∃ i, pc i = R := by
    intro R hR
    have hx : (1 / 2 : ℝ) • R.1 + (1 / 2 : ℝ) • R.2 ∈ R.interior :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hxd : (1 / 2 : ℝ) • R.1 + (1 / 2 : ℝ) • R.2 ∈ P \ endSet Q := by
      rw [hQ.diff_endSet_eq]; exact Set.mem_iUnion₂.2 ⟨R, hR, hx⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov.symm ▸ hxd)
    refine ⟨i, ?_⟩
    by_contra hne'
    exact hQ.interiors (pc i) (hpcQ i) R hR hne' _ (hpceq i ▸ hi) hx
  have hends : ∀ i, ((pc i).1 = f (tp i) ∧ (pc i).2 = f (nx i)) ∨
      ((pc i).1 = f (nx i) ∧ (pc i).2 = f (tp i)) := by
    intro i
    have hnd : (pc i).1 ≠ (pc i).2 := hQ.nondeg _ (hpcQ i)
    have hclosure : (pc i).seg ⊆ Z i := by
      have hcl : closure ((pc i).interior) ⊆ Z i := by
        rw [hpceq i]
        exact closure_minimal (fun z hz => (hZeq i) ▸ Or.inl hz) (hZcompact i).isClosed
      rwa [Piece.interior, closure_openSegment] at hcl
    have hmem : ∀ z, z = (pc i).1 ∨ z = (pc i).2 → z = f (tp i) ∨ z = f (nx i) := by
      intro z hz
      have hzseg : z ∈ (pc i).seg := by
        rcases hz with rfl | rfl
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      rcases (hZeq i) ▸ hclosure hzseg with hzG | hzE
      · exfalso
        rw [← hpceq i] at hzG
        rcases hz with rfl | rfl
        exacts [hnd (left_mem_openSegment_iff.1 hzG), hnd (right_mem_openSegment_iff.1 hzG)]
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hzE
    exact pair_eq_of_mem_pair hnd (hmem _ (Or.inl rfl)) (hmem _ (Or.inr rfl))
  have hpcseg : ∀ i, (pc i).seg = segment ℝ (f (tp i)) (f (nx i)) := by
    intro i
    rcases hends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Piece.seg, h1, h2]
    · rw [Piece.seg, h1, h2, segment_symm]
  have hn0 : 0 < n := par_card_pos hcard h0TF
  have htp0 : tp ⟨0, hn0⟩ = 0 := par_zero hcard hTle h0TF
  set vf : ℕ → Plane := fun k => if h : k < n then f (par TF hcard ⟨k, h⟩) else b with hvf
  have hvflt : ∀ (k : ℕ) (hk : k < n), vf k = f (tp ⟨k, hk⟩) := by
    intro k hk; rw [hvf]; simp only [dif_pos hk, htp]
  have hvfn : vf n = b := by rw [hvf]; simp only [dif_neg (lt_irrefl n)]
  have hvfsucc : ∀ (k : ℕ) (hk : k < n), vf (k + 1) = f (nx ⟨k, hk⟩) := by
    intro k hk
    by_cases hk1 : k + 1 < n
    · rw [hvflt (k + 1) hk1, htp, hnx, parNext,
        dif_pos (show (⟨k, hk⟩ : Fin n).val + 1 < n from hk1)]
      rfl
    · have : k + 1 = n := by omega
      rw [this, hvfn, hnx, parNext,
        dif_neg (show ¬ ((⟨k, hk⟩ : Fin n).val + 1 < n) from hk1), hf1]
  have hvfinj : ∀ i < n + 1, ∀ j < n + 1, vf i = vf j → i = j := by
    have hkey : ∀ i < n, ∀ j < n, vf i = vf j → i = j := by
      intro i hi j hj he
      rw [hvflt i hi, hvflt j hj] at he
      have h1 := hinj (hIco _ (hTle _ (par_mem hcard ⟨i, hi⟩)))
        (hIco _ (hTle _ (par_mem hcard ⟨j, hj⟩))) he
      exact congrArg Fin.val ((TF.orderEmbOfFin hcard).injective h1)
    have hlast : ∀ i < n, vf i ≠ vf n := by
      intro i hi he
      rw [hvflt i hi, hvfn, ← hf1] at he
      have h1 := hinj (hIco _ (hTle _ (par_mem hcard ⟨i, hi⟩))) one_mem_I he
      exact absurd (h1 ▸ (hTle _ (par_mem hcard ⟨i, hi⟩)).2) (lt_irrefl 1)
    intro i hi j hj he
    rcases Nat.lt_or_ge i n with hi' | hi'
    · rcases Nat.lt_or_ge j n with hj' | hj'
      · exact hkey i hi' j hj' he
      · exact absurd (show j = n by omega ▸ he) (hlast i hi')
    · rcases Nat.lt_or_ge j n with hj' | hj'
      · exact absurd (show i = n by omega ▸ he.symm) (hlast j hj')
      · omega
  obtain ⟨w, hwinj, hwval⟩ := exists_injective_extend vf hvfinj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hwedge : ∀ (i : ℕ) (hi : i < m + 1),
      segment ℝ (w i) (w (i + 1)) = (pc ⟨i, hi⟩).seg := by
    intro i hi
    rw [hwval i (by omega), hwval (i + 1) (by omega), hvflt i hi, hvfsucc i hi, hpcseg]
  have hmeet : ∀ i ≤ m, ∀ j ≤ m, i ≠ j →
      segment ℝ (w i) (w (i + 1)) ∩ segment ℝ (w j) (w (j + 1)) ⊆ {w i, w (i + 1)} := by
    intro i hi j hj hij
    rw [hwedge i (by omega), hwedge j (by omega)]
    have hne' : pc ⟨i, by omega⟩ ≠ pc ⟨j, by omega⟩ := fun he =>
      hij (congrArg Fin.val (hpcinj he))
    refine le_trans (hQ.seg_inter_subset (hpcQ _) (hpcQ _) hne') ?_
    have hwi : w i = f (tp ⟨i, by omega⟩) := by rw [hwval i (by omega), hvflt i (by omega)]
    have hwi' : w (i + 1) = f (nx ⟨i, by omega⟩) := by
      rw [hwval (i + 1) (by omega), hvfsucc i (by omega)]
    rcases hends ⟨i, by omega⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ← hwi, ← hwi']
    · rw [h1, h2, ← hwi, ← hwi', Set.pair_comm]
  have hcarrier : (⋃ i, ⋃ (_ : i ≤ m), segment ℝ (w i) (w (i + 1))) = P := by
    rw [← hQ.cover_eq]
    refine Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion_le_nat.1 hz
      rw [hwedge i (by omega)] at hzi
      exact mem_cover (hpcQ _) hzi
    · obtain ⟨R, hR, hzR⟩ := ClosedPolygon.exists_of_mem_cover hz
      obtain ⟨i, rfl⟩ := hpcsurj R hR
      refine mem_iUnion_le_nat.2 ⟨i.val, by omega, ?_⟩
      rw [hwedge i.val i.isLt]
      exact hzR
  have hzero : w 0 = a := by rw [hwval 0 (by omega), hvflt 0 hn0, htp0, hf0]
  have hlastv : w (m + 1) = b := by rw [hwval (m + 1) (by omega), hvfn]
  exact ⟨m, ⟨w, hwinj, hmeet⟩, hcarrier, hzero, hlastv⟩
theorem isPolyArcCarrier_of_isPolygonal {P : Set Plane} {a b : Plane}
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) : IsPolyArcCarrier P a b := by
  obtain ⟨n, A, hcar, h0, hlast⟩ := exists_preArc_of_isArcBetween hP hpoly
  obtain ⟨m, B, hcar', h0', hlast'⟩ := PreArc.exists_polyArc n A
  exact ⟨m, B, by rw [hcar', hcar], by rw [h0', h0], by rw [hlast', hlast]⟩
theorem hasArcCollars_of_isPolygonal {D P : Set Plane} {a b : Plane} (hD : IsOpen D)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D)
    (hP : IsArcBetween P a b) (hpoly : IsPolygonal P) : HasArcCollars D P :=
  hasArcCollars hD ha hb hPD (isPolyArcCarrier_of_isPolygonal hP hpoly)
theorem crosscut_at_most_two_of_isPolygonal {D P : Set Plane} {a b : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D) :
    ∃ zL ∈ D \ P, ∃ zR ∈ D \ P, ∀ x ∈ D \ P,
      x ∈ connectedComponentIn (D \ P) zL ∨ x ∈ connectedComponentIn (D \ P) zR :=
  crosscut_at_most_two hDopen hDconn hP hPpoly ha hb hPD
    (hasArcCollars_of_isPolygonal hDopen ha hb hPD hP hPpoly)
theorem crosscut_components_exhaust_of_isPolygonal {D P : Set Plane} {a b v₁ v₂ : Plane}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hP : IsArcBetween P a b) (hPpoly : IsPolygonal P)
    (ha : a ∉ D) (hb : b ∉ D) (hPD : P \ {a, b} ⊆ D)
    (h₁ : v₁ ∈ D \ P) (h₂ : v₂ ∈ D \ P)
    (hne : connectedComponentIn (D \ P) v₁ ≠ connectedComponentIn (D \ P) v₂) :
    ∀ x ∈ D \ P, x ∈ connectedComponentIn (D \ P) v₁ ∨ x ∈ connectedComponentIn (D \ P) v₂ :=
  crosscut_components_exhaust hDopen hDconn hP hPpoly ha hb hPD
    (hasArcCollars_of_isPolygonal hDopen ha hb hPD hP hPpoly) h₁ h₂ hne
variable {C P A₁ A₂ : Set Plane} {p q : Plane}
theorem IsCrosscut.hasArcCollars (h : IsCrosscut C P p q) : HasArcCollars (inside C) P :=
  Schoenflies.hasArcCollars (isOpen_inside h.curve.isClosed) h.left_notMem_inside
    h.right_notMem_inside h.sdiff_subset (isPolyArcCarrier_of_isPolygonal h.arc h.polygonal)
theorem general_crosscut' (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) ∧
      (∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P)) ∧
      (∀ z ∈ inside (A₂ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      (∀ z ∈ inside C \ P, connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P) ∨
        connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      closure (inside (A₁ ∪ P)) ∩ C = A₁ ∧ closure (inside (A₂ ∪ P)) ∩ C = A₂ :=
  general_crosscut hjordan h hcut h.hasArcCollars
theorem general_crosscut_three_regions'
    (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    (C ∪ P)ᶜ = outside C ∪ inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      (∀ z ∈ outside C, connectedComponentIn (C ∪ P)ᶜ z = outside C) ∧
      (∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (C ∪ P)ᶜ z = inside (A₁ ∪ P)) ∧
      (∀ z ∈ inside (A₂ ∪ P), connectedComponentIn (C ∪ P)ᶜ z = inside (A₂ ∪ P)) ∧
      (∀ z ∈ (C ∪ P)ᶜ, connectedComponentIn (C ∪ P)ᶜ z = outside C ∨
        connectedComponentIn (C ∪ P)ᶜ z = inside (A₁ ∪ P) ∨
        connectedComponentIn (C ∪ P)ᶜ z = inside (A₂ ∪ P)) ∧
      Disjoint (outside C) (inside (A₁ ∪ P)) ∧ Disjoint (outside C) (inside (A₂ ∪ P)) ∧
        Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      outside C ≠ inside (A₁ ∪ P) ∧ outside C ≠ inside (A₂ ∪ P) ∧
        inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) ∧
      frontier (outside C) = C ∧ frontier (inside (A₁ ∪ P)) = A₁ ∪ P ∧
        frontier (inside (A₂ ∪ P)) = A₂ ∪ P :=
  general_crosscut_three_regions hjordan h hcut h.hasArcCollars
end Schoenflies
end


-- === MOD: Schoenflies.Graph.TwoConnected ===
section
open Set
variable {α β : Type*} {G H K G₁ G₂ : Graph α β} {a b s t u v w x y z : α} {e f : β}
  {W : List β} {X : Set α} {F : Set β}
namespace Graph
theorem mem_deleteVerts_singleton : y ∈ V(G.deleteVerts {x}) ↔ y ∈ V(G) ∧ y ≠ x := by
  simp
theorem mem_deleteVerts_singleton_of_ne (hy : y ∈ V(G)) (hyx : y ≠ x) :
    y ∈ V(G.deleteVerts {x}) :=
  mem_deleteVerts_singleton.2 ⟨hy, hyx⟩
theorem deleteVerts_singleton_eq_self (hx : x ∉ V(G)) : G.deleteVerts {x} = G := by
  rw [deleteVerts, sdiff_singleton_eq_self hx, induce_vertexSet]
theorem deleteVerts_mono (h : G ≤ H) (X : Set α) : G.deleteVerts X ≤ H.deleteVerts X where
  vertexSet_mono := by
    simp only [vertexSet_deleteVerts]
    exact sdiff_subset_sdiff_left h.vertexSet_mono
  isLink_mono e x y hl := by
    rw [deleteVerts_isLink] at hl ⊢
    exact ⟨h.isLink_mono hl.1, hl.2.1, hl.2.2⟩
theorem IsWalk.deleteVerts_singleton (h : G.IsWalk u W v) (hx : x ∉ G.walkVertices u W) :
    (G.deleteVerts {x}).IsWalk u W v := by
  have hux : u ≠ x := fun hh ↦ hx (hh ▸ mem_walkVertices_self)
  refine h.anti deleteVerts_le (mem_deleteVerts_singleton_of_ne h.left_mem hux) fun g hg ↦ ?_
  obtain ⟨c, d, hcd⟩ := exists_isLink_of_mem_edgeSet (h.edge_mem hg)
  have hc : c ≠ x := fun hh ↦ hx (hh ▸ mem_walkVertices_of_mem_covered ⟨g, hg, hcd.inc_left⟩)
  have hd : d ≠ x := fun hh ↦ hx (hh ▸ mem_walkVertices_of_mem_covered ⟨g, hg, hcd.inc_right⟩)
  rw [edgeSet_deleteVerts]
  exact ⟨c, d, hcd, by simpa using hc, by simpa using hd⟩
theorem IsWalk.notMem_of_inc_of_deleteVerts (h : (G.deleteVerts {x}).IsWalk u W v)
    (hx : G.Inc e x) : e ∉ W := by
  intro he
  have hmem := h.edge_mem he
  rw [edgeSet_deleteVerts] at hmem
  obtain ⟨c, d, hcd, hc, hd⟩ := hmem
  obtain ⟨y, hy⟩ := hx
  rcases hy.left_eq_or_eq hcd with rfl | rfl
  exacts [hc rfl, hd rfl]
theorem Reaches.deleteEdges_of_deleteVerts (h : (G.deleteVerts {x}).Reaches u v)
    (hx : G.Inc e x) : (G.deleteEdges {e}).Reaches u v := by
  obtain ⟨P, hP⟩ := h
  have he : e ∉ P := hP.notMem_of_inc_of_deleteVerts hx
  exact ⟨P, (hP.mono deleteVerts_le).deleteEdges fun g hg hgF ↦ he (mem_singleton_iff.1 hgF ▸ hg)⟩
theorem Connected.deleteVerts_singleton_of_notMem (h : G.Connected) (hx : x ∉ V(G)) :
    (G.deleteVerts {x}).Connected := by
  rwa [deleteVerts_singleton_eq_self hx]
public def IsCutVertex (G : Graph α β) (x : α) : Prop :=
  x ∈ V(G) ∧ ¬ (G.deleteVerts {x}).Connected
public def HasThreeVertices (G : Graph α β) : Prop :=
  ∃ a ∈ V(G), ∃ b ∈ V(G), ∃ c ∈ V(G), a ≠ b ∧ a ≠ c ∧ b ≠ c
theorem hasThreeVertices_iff_ncard (hV : V(G).Finite) : G.HasThreeVertices ↔ 3 ≤ V(G).ncard :=
  (Set.two_lt_ncard hV).symm
theorem HasThreeVertices.mono (h : G.HasThreeVertices) (hV : V(G) ⊆ V(H)) :
    H.HasThreeVertices := by
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := h
  exact ⟨p, hV hp, q, hV hq, r, hV hr, hpq, hpr, hqr⟩
theorem HasThreeVertices.exists_ne_ne (h : G.HasThreeVertices) (u v : α) :
    ∃ w ∈ V(G), w ≠ u ∧ w ≠ v := by
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := h
  by_contra hcon
  push Not at hcon
  have key : ∀ z ∈ V(G), z = u ∨ z = v := fun z hz ↦ (em (z = u)).imp id (hcon z hz)
  rcases key p hp with rfl | rfl <;> rcases key q hq with rfl | rfl <;>
    rcases key r hr with rfl | rfl <;> simp_all
public structure IsTwoConnected (G : Graph α β) : Prop where
  hasThreeVertices : G.HasThreeVertices
  connected : G.Connected
  deleteVerts_connected : ∀ ⦃x⦄, x ∈ V(G) → (G.deleteVerts {x}).Connected
theorem IsTwoConnected.deleteVerts_connected' (h : G.IsTwoConnected) (x : α) :
    (G.deleteVerts {x}).Connected := by
  by_cases hx : x ∈ V(G)
  · exact h.deleteVerts_connected hx
  · exact h.connected.deleteVerts_singleton_of_notMem hx
theorem IsTwoConnected.no_cut_vertex (h : G.IsTwoConnected) (x : α) : ¬ G.IsCutVertex x :=
  fun hcut ↦ hcut.2 (h.deleteVerts_connected hcut.1)
theorem not_isTwoConnected_banana (u v : α) (F : Set β) : ¬ (banana u v F).IsTwoConnected := by
  intro h
  obtain ⟨w, hw, hwu, hwv⟩ := h.hasThreeVertices.exists_ne_ne u v
  rcases (hw : w ∈ ({u, v} : Set α)) with rfl | rfl
  exacts [hwu rfl, hwv rfl]
theorem IsTwoConnected.no_bridge (h : G.IsTwoConnected) (hl : G.IsLink e u v) :
    (G.deleteEdges {e}).Reaches u v := by
  rcases eq_or_ne u v with rfl | huv
  · exact Reaches.refl (by simpa using hl.left_mem)
  obtain ⟨w, hw, hwu, hwv⟩ := h.hasThreeVertices.exists_ne_ne u v
  have h₁ : (G.deleteVerts {v}).Reaches u w :=
    (h.deleteVerts_connected' v).reaches (mem_deleteVerts_singleton_of_ne hl.left_mem huv)
      (mem_deleteVerts_singleton_of_ne hw hwv)
  have h₂ : (G.deleteVerts {u}).Reaches w v :=
    (h.deleteVerts_connected' u).reaches (mem_deleteVerts_singleton_of_ne hw hwu)
      (mem_deleteVerts_singleton_of_ne hl.right_mem (Ne.symm huv))
  exact (h₁.deleteEdges_of_deleteVerts hl.inc_right).trans
    (h₂.deleteEdges_of_deleteVerts hl.inc_left)
protected def union (G H : Graph α β) : Graph α β where
  vertexSet := V(G) ∪ V(H)
  edgeSet := E(G) ∪ E(H)
  IsLink e x y := G.IsLink e x y ∨ (e ∉ E(G) ∧ H.IsLink e x y)
  isLink_symm e _ :=
    { symm := by
        rintro x y (hxy | ⟨he, hxy⟩)
        exacts [Or.inl hxy.symm, Or.inr ⟨he, hxy.symm⟩] }
  eq_or_eq_of_isLink_of_isLink := by
    rintro g x y c d (hxy | ⟨hg, hxy⟩) (hcd | ⟨hg', hcd⟩)
    · exact hxy.left_eq_or_eq hcd
    · exact absurd hxy.edge_mem hg'
    · exact absurd hcd.edge_mem hg
    · exact hxy.left_eq_or_eq hcd
  edge_mem_iff_exists_isLink g := by
    constructor
    · rintro (hg | hg)
      · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hg
        exact ⟨x, y, Or.inl hxy⟩
      · by_cases hgG : g ∈ E(G)
        · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hgG
          exact ⟨x, y, Or.inl hxy⟩
        · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hg
          exact ⟨x, y, Or.inr ⟨hgG, hxy⟩⟩
    · rintro ⟨x, y, (hxy | ⟨-, hxy⟩)⟩
      exacts [Or.inl hxy.edge_mem, Or.inr hxy.edge_mem]
  left_mem_of_isLink := by
    rintro g x y (hxy | ⟨-, hxy⟩)
    exacts [Or.inl hxy.left_mem, Or.inr hxy.left_mem]
@[simp]
theorem vertexSet_union (G H : Graph α β) : V(G.union H) = V(G) ∪ V(H) := rfl
@[simp]
theorem edgeSet_union (G H : Graph α β) : E(G.union H) = E(G) ∪ E(H) := rfl
theorem union_isLink :
    (G.union H).IsLink e x y ↔ G.IsLink e x y ∨ (e ∉ E(G) ∧ H.IsLink e x y) := Iff.rfl
theorem left_le_union (G H : Graph α β) : G ≤ G.union H where
  vertexSet_mono := subset_union_left
  isLink_mono _ _ _ h := Or.inl h
theorem union_le (hGK : G ≤ K) (hHK : H ≤ K) : G.union H ≤ K where
  vertexSet_mono := Set.union_subset hGK.vertexSet_mono hHK.vertexSet_mono
  isLink_mono := by
    rintro g p q (h | ⟨-, h⟩)
    exacts [hGK.isLink_mono h, hHK.isLink_mono h]
theorem Compatible.right_le_union (h : G.Compatible H) : H ≤ G.union H where
  vertexSet_mono := subset_union_right
  isLink_mono e x y hxy := by
    by_cases hg : e ∈ E(G)
    · exact Or.inl ((h.isLink_congr hg hxy.edge_mem).2 hxy)
    · exact Or.inr ⟨hg, hxy⟩
theorem Compatible.union_isLink (h : G.Compatible H) :
    (G.union H).IsLink e x y ↔ G.IsLink e x y ∨ H.IsLink e x y := by
  refine ⟨fun hxy ↦ hxy.imp id (·.2), fun hxy ↦ ?_⟩
  rcases hxy with hxy | hxy
  · exact Or.inl hxy
  · exact h.right_le_union.isLink_mono hxy
theorem Connected.of_two_subgraphs (h₁ : G₁ ≤ K) (h₂ : G₂ ≤ K) (hV : V(K) ⊆ V(G₁) ∪ V(G₂))
    (hc₁ : G₁.Connected) (hc₂ : G₂.Connected) (hs₁ : s ∈ V(G₁)) (hs₂ : s ∈ V(G₂)) :
    K.Connected := by
  refine Connected.of_hub (h₁.vertexSet_mono hs₁) fun z hz ↦ ?_
  rcases hV hz with hz' | hz'
  · exact (hc₁.reaches hs₁ hz').mono h₁
  · exact (hc₂.reaches hs₂ hz').mono h₂
theorem Compatible.union_connected (h : G.Compatible H) (hG : G.Connected) (hH : H.Connected)
    (hs : s ∈ V(G)) (hs' : s ∈ V(H)) : (G.union H).Connected :=
  Connected.of_two_subgraphs (left_le_union G H) h.right_le_union subset_rfl hG hH hs hs'
theorem IsTwoConnected.union (hcompat : G.Compatible H) (hG : G.IsTwoConnected)
    (hH : H.IsTwoConnected) (hab : a ≠ b) (haG : a ∈ V(G)) (haH : a ∈ V(H)) (hbG : b ∈ V(G))
    (hbH : b ∈ V(H)) : (G.union H).IsTwoConnected where
  hasThreeVertices := hG.hasThreeVertices.mono (left_le_union G H).vertexSet_mono
  connected := hcompat.union_connected hG.connected hH.connected haG haH
  deleteVerts_connected := by
    intro x _
    obtain ⟨c, hcG, hcH, hcx⟩ : ∃ c, c ∈ V(G) ∧ c ∈ V(H) ∧ c ≠ x := by
      by_cases ha : a = x
      · exact ⟨b, hbG, hbH, by rintro rfl; exact hab ha⟩
      · exact ⟨a, haG, haH, ha⟩
    refine Connected.of_two_subgraphs (G₁ := G.deleteVerts {x}) (G₂ := H.deleteVerts {x})
      (deleteVerts_mono (left_le_union G H) _) (deleteVerts_mono hcompat.right_le_union _)
      ?_ (hG.deleteVerts_connected' x) (hH.deleteVerts_connected' x)
      (mem_deleteVerts_singleton_of_ne hcG hcx) (mem_deleteVerts_singleton_of_ne hcH hcx)
    simp [union_sdiff_distrib]
end Graph
end


-- === MOD: Schoenflies.CombinatorialInvariance ===
section
open Set Schoenflies
open scoped Graph
namespace Graph
variable {α α' β : Type*} {G : Graph α β} {f : α → α'} {u v x : α} {W : List β}
theorem IsWalk.map (f : α → α') (h : G.IsWalk u W v) : (G.map f).IsWalk (f u) W (f v) := by
  induction h with
  | nil hx => exact .nil (by simpa using Set.mem_image_of_mem f hx)
  | cons hl _ ih => exact .cons (hl.map f) ih
theorem Reaches.map (f : α → α') (h : G.Reaches u v) : (G.map f).Reaches (f u) (f v) :=
  ⟨h.choose, h.choose_spec.map f⟩
theorem Connected.map (f : α → α') (h : G.Connected) : (G.map f).Connected := by
  obtain ⟨⟨u, hu⟩, hreach⟩ := h
  refine ⟨⟨f u, by simpa using Set.mem_image_of_mem f hu⟩, ?_⟩
  rintro a ha b hb
  simp only [vertexSet_map, Set.mem_image] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  exact (hreach ha' hb').map f
theorem HasThreeVertices.map (hf : InjOn f V(G)) (h : G.HasThreeVertices) :
    (G.map f).HasThreeVertices := by
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := h
  have hmem : ∀ {z}, z ∈ V(G) → f z ∈ V(G.map f) := fun hz => by
    simpa using Set.mem_image_of_mem f hz
  exact ⟨f p, hmem hp, f q, hmem hq, f r, hmem hr, fun hcon => hpq (hf hp hq hcon),
    fun hcon => hpr (hf hp hr hcon), fun hcon => hqr (hf hq hr hcon)⟩
theorem map_deleteVerts_singleton (hf : InjOn f V(G)) (hx : x ∈ V(G)) :
    (G.map f).deleteVerts {f x} = (G.deleteVerts {x}).map f := by
  refine Graph.ext ?_ ?_
  · rw [vertexSet_deleteVerts, vertexSet_map, vertexSet_map, vertexSet_deleteVerts]
    rw [hf.image_sdiff_subset (Set.singleton_subset_iff.2 hx), Set.image_singleton]
  · intro e a b
    rw [deleteVerts_isLink]
    simp only [map_isLink, Relation.map_apply, deleteVerts_isLink, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨p, q, hpq, rfl, rfl⟩, hp, hq⟩
      exact ⟨p, q, ⟨hpq, fun h => hp (by rw [h]), fun h => hq (by rw [h])⟩, rfl, rfl⟩
    · rintro ⟨p, q, ⟨hpq, hp, hq⟩, rfl, rfl⟩
      exact ⟨⟨p, q, hpq, rfl, rfl⟩, fun h => hp (hf hpq.left_mem hx h),
        fun h => hq (hf hpq.right_mem hx h)⟩
theorem IsTwoConnected.map (hf : InjOn f V(G)) (h : G.IsTwoConnected) :
    (G.map f).IsTwoConnected where
  hasThreeVertices := h.hasThreeVertices.map hf
  connected := h.connected.map f
  deleteVerts_connected := by
    intro a ha
    simp only [vertexSet_map, Set.mem_image] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    rw [map_deleteVerts_singleton hf hx]
    exact (h.deleteVerts_connected hx).map f
theorem map_map_invFunOn [Nonempty α] (hf : InjOn f V(G)) :
    (G.map f).map (Function.invFunOn f V(G)) = G := by
  have key : G.map (Function.invFunOn f V(G) ∘ f) = G.map id :=
    map_eq_of_eqOn fun z hz => hf.leftInvOn_invFunOn hz
  rw [map_map, key, map_id]
theorem connected_map_iff (hf : InjOn f V(G)) : (G.map f).Connected ↔ G.Connected := by
  refine ⟨fun h => ?_, fun h => h.map f⟩
  obtain ⟨a, ha⟩ := h.nonempty
  rw [vertexSet_map] at ha
  obtain ⟨z, hz, -⟩ := ha
  have : Nonempty α := ⟨z⟩
  have himg : InjOn (Function.invFunOn f V(G)) V(G.map f) := by
    rw [vertexSet_map]; exact Function.invFunOn_injOn_image f V(G)
  have := h.map (Function.invFunOn f V(G))
  rwa [map_map_invFunOn hf] at this
theorem isTwoConnected_map_iff (hf : InjOn f V(G)) :
    (G.map f).IsTwoConnected ↔ G.IsTwoConnected := by
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  obtain ⟨a, ha⟩ := h.connected.nonempty
  rw [vertexSet_map] at ha
  obtain ⟨z, hz, -⟩ := ha
  have : Nonempty α := ⟨z⟩
  have himg : InjOn (Function.invFunOn f V(G)) V(G.map f) := by
    rw [vertexSet_map]; exact Function.invFunOn_injOn_image f V(G)
  have := h.map himg
  rwa [map_map_invFunOn hf] at this
variable {δ : Type*} {H K : Graph Plane δ} {drawing : δ → ℝ → Plane}
theorem pointSet_mono (h : H ≤ K) : pointSet H drawing ⊆ pointSet K drawing :=
  Set.union_subset_union h.vertexSet_mono
    (Set.biUnion_subset_biUnion_left h.edgeSet_mono)
end Graph
namespace Schoenflies
open Graph
variable {γ : Type*}
public structure CellStructure (γ : Type*) where
  skel : Graph γ γ
  faces : Set γ
  outerGraph : Graph γ γ
  outerGraph_le : outerGraph ≤ skel
  boundary : γ → List γ
  sub : γ → γ → Prop
  finite_vertexSet : V(skel).Finite
  finite_edgeSet : E(skel).Finite
  finite_faces : faces.Finite
  disjoint_vertexSet_edgeSet : Disjoint V(skel) E(skel)
  disjoint_faces_vertexSet : Disjoint faces V(skel)
  disjoint_faces_edgeSet : Disjoint faces E(skel)
namespace CellStructure
variable (S : CellStructure γ)
public def cells : Set γ := V(S.skel) ∪ E(S.skel) ∪ S.faces
public def outerCells : Set γ := V(S.outerGraph) ∪ E(S.outerGraph)
public def supercells (σ : γ) : Set γ := {τ | S.sub σ τ}
public def MeetsOuter (τ : γ) : Prop := ∃ κ ∈ S.outerCells, S.sub κ τ
theorem mem_supercells {σ τ : γ} : τ ∈ S.supercells σ ↔ S.sub σ τ := Iff.rfl
theorem supercells_subset_of_sub (htrans : ∀ ⦃a b c⦄, S.sub a b → S.sub b c → S.sub a c)
    {σ τ : γ} (h : S.sub σ τ) :
    S.supercells τ ⊆ S.supercells σ := fun _ hρ => htrans h hρ
public structure Realization (S : CellStructure γ) where
  pos : γ → Plane
  drawing : γ → ℝ → Plane
  injOn_pos : InjOn pos V(S.skel)
  isDrawing : IsDrawing (S.skel.map pos) drawing
  cell : γ → Set Plane
  cell_vertex : ∀ ⦃v⦄, v ∈ V(S.skel) → cell v = {pos v}
  cell_edge : ∀ ⦃e x y⦄, S.skel.IsLink e x y → cell e = edgeArc drawing e \ {pos x, pos y}
namespace Realization
variable {S}
variable (R : S.Realization)
public def graph : Graph Plane γ := S.skel.map R.pos
@[simp] theorem vertexSet_graph : V(R.graph) = R.pos '' V(S.skel) := vertexSet_map _ _
@[simp] theorem edgeSet_graph : E(R.graph) = E(S.skel) := edgeSet_map _ _
public instance finite_graph : (R.graph).Finite where
  finite_vertexSet := by rw [vertexSet_graph]; exact S.finite_vertexSet.image _
  finite_edgeSet := by rw [edgeSet_graph]; exact S.finite_edgeSet
public def skeletonSet : Set Plane := pointSet R.graph R.drawing
public def outerSet : Set Plane := pointSet (S.outerGraph.map R.pos) R.drawing
public def nonboundary : Set Plane := R.skeletonSet \ R.outerSet
public def star (σ : γ) : Set Plane := ⋃ τ ∈ S.supercells σ, closure (R.cell τ)
theorem outerSet_subset_skeletonSet : R.outerSet ⊆ R.skeletonSet :=
  pointSet_mono (S.outerGraph_le.map R.pos)
theorem isCompact_skeletonSet : IsCompact R.skeletonSet :=
  @IsDrawing.isCompact_pointSet _ _ _ R.finite_graph R.isDrawing
theorem cell_subset_skeletonSet {R : S.Realization} {κ : γ}
    (hκ : κ ∈ V(S.skel) ∪ E(S.skel)) : R.cell κ ⊆ R.skeletonSet := by
  rcases hκ with hv | he
  · rw [R.cell_vertex hv]
    exact Set.singleton_subset_iff.2 (vertexSet_subset_pointSet
      (by rw [Realization.vertexSet_graph]; exact ⟨κ, hv, rfl⟩))
  · obtain ⟨a, b, hl⟩ := exists_isLink_of_mem_edgeSet he
    rw [R.cell_edge hl]
    exact Set.sdiff_subset.trans (edgeArc_subset_pointSet
      (by rw [Realization.edgeSet_graph]; exact he))
end Realization
public structure SkeletonHomeo {S : CellStructure γ} (R₁ R₂ : S.Realization) where
  toFun : Plane → Plane
  invFun : Plane → Plane
  continuousOn_toFun : ContinuousOn toFun R₁.skeletonSet
  continuousOn_invFun : ContinuousOn invFun R₂.skeletonSet
  leftInvOn : LeftInvOn invFun toFun R₁.skeletonSet
  rightInvOn : RightInvOn invFun toFun R₂.skeletonSet
  pos_apply : ∀ ⦃v⦄, v ∈ V(S.skel) → toFun (R₁.pos v) = R₂.pos v
  edgeArc_image : ∀ ⦃e⦄, e ∈ E(S.skel) → toFun '' edgeArc R₁.drawing e = edgeArc R₂.drawing e
namespace SkeletonHomeo
variable {S} {R₁ R₂ : S.Realization} (g : SkeletonHomeo R₁ R₂)
theorem image_pointSet_map {H : Graph γ γ} (hH : H ≤ S.skel) :
    g.toFun '' pointSet (H.map R₁.pos) R₁.drawing = pointSet (H.map R₂.pos) R₂.drawing := by
  rw [pointSet, pointSet, Set.image_union, Set.image_iUnion₂]
  congr 1
  · rw [vertexSet_map, vertexSet_map, ← Set.image_comp]
    exact Set.image_congr fun v hv => g.pos_apply (hH.vertexSet_mono hv)
  · rw [edgeSet_map]
    exact Set.iUnion₂_congr fun e he => g.edgeArc_image (hH.edgeSet_mono he)
theorem image_skeletonSet : g.toFun '' R₁.skeletonSet = R₂.skeletonSet :=
  g.image_pointSet_map le_rfl
theorem image_outerSet : g.toFun '' R₁.outerSet = R₂.outerSet :=
  g.image_pointSet_map S.outerGraph_le
theorem injOn : InjOn g.toFun R₁.skeletonSet := g.leftInvOn.injOn
public def symm : SkeletonHomeo R₂ R₁ where
  toFun := g.invFun
  invFun := g.toFun
  continuousOn_toFun := g.continuousOn_invFun
  continuousOn_invFun := g.continuousOn_toFun
  leftInvOn := g.rightInvOn
  rightInvOn := g.leftInvOn
  pos_apply := by
    intro v hv
    have hmem : R₁.pos v ∈ R₁.skeletonSet :=
      vertexSet_subset_pointSet (by rw [Realization.vertexSet_graph]; exact ⟨v, hv, rfl⟩)
    rw [← g.pos_apply hv, g.leftInvOn hmem]
  edgeArc_image := by
    intro e he
    have hsub : edgeArc R₁.drawing e ⊆ R₁.skeletonSet :=
      edgeArc_subset_pointSet (by rwa [Realization.edgeSet_graph])
    rw [← g.edgeArc_image he]
    exact g.leftInvOn.image_image' hsub
@[simp] theorem symm_toFun : g.symm.toFun = g.invFun := rfl
theorem image_nonboundary : g.toFun '' R₁.nonboundary = R₂.nonboundary := by
  have : g.toFun '' (R₁.skeletonSet \ R₁.outerSet) = R₂.skeletonSet \ R₂.outerSet := by
    rw [g.injOn.image_sdiff_subset R₁.outerSet_subset_skeletonSet, g.image_skeletonSet,
      g.image_outerSet]
  exact this
theorem isConnected_nonboundary_iff (g : SkeletonHomeo R₁ R₂) :
    IsConnected R₁.nonboundary ↔ IsConnected R₂.nonboundary := by
  constructor
  · intro h
    rw [← g.image_nonboundary]
    exact h.image _ (g.continuousOn_toFun.mono Set.sdiff_subset)
  · intro h
    rw [← g.symm.image_nonboundary]
    exact h.image _ (g.symm.continuousOn_toFun.mono Set.sdiff_subset)
theorem isPreconnected_nonboundary_iff (g : SkeletonHomeo R₁ R₂) :
    IsPreconnected R₁.nonboundary ↔ IsPreconnected R₂.nonboundary := by
  constructor
  · intro h
    rw [← g.image_nonboundary]
    exact h.image _ (g.continuousOn_toFun.mono Set.sdiff_subset)
  · intro h
    rw [← g.symm.image_nonboundary]
    exact h.image _ (g.symm.continuousOn_toFun.mono Set.sdiff_subset)
end SkeletonHomeo
variable {S}
theorem Realization.graph_eq_map (R : S.Realization) : R.graph = S.skel.map R.pos := rfl
theorem Realization.edgeSet_graph_congr (R₁ R₂ : S.Realization) : E(R₁.graph) = E(R₂.graph) := by
  rw [Realization.edgeSet_graph, Realization.edgeSet_graph]
theorem Realization.connected_congr (R₁ R₂ : S.Realization) :
    R₁.graph.Connected ↔ R₂.graph.Connected :=
  (connected_map_iff R₁.injOn_pos).trans (connected_map_iff R₂.injOn_pos).symm
theorem Realization.isTwoConnected_congr (R₁ R₂ : S.Realization) :
    R₁.graph.IsTwoConnected ↔ R₂.graph.IsTwoConnected :=
  (isTwoConnected_map_iff R₁.injOn_pos).trans (isTwoConnected_map_iff R₂.injOn_pos).symm
theorem Realization.star_mono (R : S.Realization) {σ τ : γ}
    (h : S.supercells σ ⊆ S.supercells τ) : R.star σ ⊆ R.star τ :=
  Set.biUnion_subset_biUnion_left h
theorem Realization.star_transfer (R₁ R₂ : S.Realization) {σ τ : γ}
    (h : S.supercells σ ⊆ S.supercells τ) :
    R₁.star σ ⊆ R₁.star τ ∧ R₂.star σ ⊆ R₂.star τ :=
  ⟨R₁.star_mono h, R₂.star_mono h⟩
theorem Realization.star_subset_of_sub (R : S.Realization)
    (htrans : ∀ ⦃a b c⦄, S.sub a b → S.sub b c → S.sub a c) {σ τ : γ} (h : S.sub σ τ) :
    R.star τ ⊆ R.star σ :=
  R.star_mono (S.supercells_subset_of_sub htrans h)
public def OuterEdgeUniqueFace (S : CellStructure γ) : Prop :=
  ∀ ⦃e⦄, e ∈ E(S.outerGraph) → ∃! F, F ∈ S.faces ∧ S.sub e F
theorem outerEdge_face_corresponds (h : OuterEdgeUniqueFace S) {e : γ}
    (he : e ∈ E(S.outerGraph)) :
    ∃ F, F ∈ S.faces ∧ S.sub e F ∧ ∀ T, T ∈ S.faces → S.sub e T → T = F := by
  obtain ⟨F, ⟨hF, hsub⟩, huniq⟩ := h he
  exact ⟨F, hF, hsub, fun T hT hTsub => huniq T ⟨hT, hTsub⟩⟩
theorem combinatorial_invariance {R₁ R₂ : S.Realization} (g : SkeletonHomeo R₁ R₂) :
    (E(R₁.graph) = E(R₂.graph) ∧
      (R₁.graph.IsTwoConnected ↔ R₂.graph.IsTwoConnected) ∧
      g.toFun '' R₁.outerSet = R₂.outerSet) ∧
    (g.toFun '' R₁.nonboundary = R₂.nonboundary ∧
      (IsConnected R₁.nonboundary ↔ IsConnected R₂.nonboundary)) ∧
    (∀ σ τ : γ, S.supercells σ ⊆ S.supercells τ →
      R₁.star σ ⊆ R₁.star τ ∧ R₂.star σ ⊆ R₂.star τ) :=
  ⟨⟨R₁.edgeSet_graph_congr R₂, R₁.isTwoConnected_congr R₂, g.image_outerSet⟩,
    ⟨g.image_nonboundary, g.isConnected_nonboundary_iff⟩,
    fun _ _ h => Realization.star_transfer R₁ R₂ h⟩
end CellStructure
end Schoenflies
end


-- === MOD: Schoenflies.Graph.Component ===
section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G H : Graph α β} {u v w x y z a b c d p q : α} {e f : β}
  {W W' P Q : List β} {S : Set α}
public def component (G : Graph α β) (u : α) : Set α := {v | G.Reaches u v}
theorem mem_component_iff : v ∈ G.component u ↔ G.Reaches u v := Iff.rfl
theorem component_subset_vertexSet : G.component u ⊆ V(G) := fun _ h ↦ Reaches.right_mem h
theorem mem_component_self (hu : u ∈ V(G)) : u ∈ G.component u := Reaches.refl hu
theorem component_nonempty (hu : u ∈ V(G)) : (G.component u).Nonempty :=
  ⟨u, mem_component_self hu⟩
theorem component_eq_empty (hu : u ∉ V(G)) : G.component u = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ hu (Reaches.left_mem h)
theorem mem_component_of_reaches (hv : v ∈ G.component u) (h : G.Reaches v w) :
    w ∈ G.component u :=
  Reaches.trans hv h
theorem mem_component_of_isLink (hx : x ∈ G.component u) (hl : G.IsLink e x y) :
    y ∈ G.component u :=
  mem_component_of_reaches hx (Reaches.of_isLink hl)
theorem mem_component_comm : v ∈ G.component u ↔ u ∈ G.component v := reaches_comm
theorem component_eq_of_mem (hv : v ∈ G.component u) : G.component v = G.component u :=
  Set.ext fun _ ↦ ⟨fun h ↦ Reaches.trans hv h, fun h ↦ Reaches.trans (Reaches.symm hv) h⟩
theorem component_eq_or_disjoint (u v : α) :
    G.component u = G.component v ∨ Disjoint (G.component u) (G.component v) := by
  rcases em (∃ w, w ∈ G.component u ∧ w ∈ G.component v) with ⟨w, hu, hv⟩ | hne
  · exact Or.inl ((component_eq_of_mem hu).symm.trans (component_eq_of_mem hv))
  · exact Or.inr (Set.disjoint_left.2 fun w hw hw' ↦ hne ⟨w, hw, hw'⟩)
theorem iUnion_component (G : Graph α β) : ⋃ u ∈ V(G), G.component u = V(G) :=
  Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ component_subset_vertexSet)
    fun _ hx ↦ Set.mem_biUnion hx (mem_component_self hx)
theorem induce_component_le : G.induce (G.component u) ≤ G :=
  induce_le component_subset_vertexSet
@[simp]
theorem mem_vertexSet_induce_component : v ∈ V(G.induce (G.component u)) ↔ G.Reaches u v :=
  Iff.rfl
theorem IsWalk.walkVertices_subset_component (h : G.IsWalk x W y) (hx : x ∈ G.component u) :
    G.walkVertices x W ⊆ G.component u := by
  induction h with
  | nil => simpa using hx
  | @cons x' w y e W hl _ ih =>
    intro z hz
    rcases mem_walkVertices_cons hl hz with rfl | hz'
    · exact hx
    · exact ih (mem_component_of_isLink hx hl) hz'
theorem IsWalk.induce_component (h : G.IsWalk x W y) (hx : x ∈ G.component u) :
    (G.induce (G.component u)).IsWalk x W y := by
  refine h.anti induce_component_le hx fun g hg ↦ ?_
  obtain ⟨s, t, hst⟩ := exists_isLink_of_mem_edgeSet (h.edge_mem hg)
  exact ⟨s, t, hst,
    h.walkVertices_subset_component hx (mem_walkVertices_of_mem_covered ⟨g, hg, hst.inc_left⟩),
    h.walkVertices_subset_component hx (mem_walkVertices_of_mem_covered ⟨g, hg, hst.inc_right⟩)⟩
theorem induce_component_connected (hu : u ∈ V(G)) : (G.induce (G.component u)).Connected := by
  refine Connected.of_hub (mem_component_self hu) fun z hz ↦ ?_
  obtain ⟨W, hW⟩ := mem_component_iff.1 hz
  exact ⟨W, hW.induce_component (mem_component_self hu)⟩
theorem exists_minLength_isWalk (h : G.Reaches u v) :
    ∃ W, G.IsWalk u W v ∧ ∀ W', G.IsWalk u W' v → W.length ≤ W'.length := by
  classical
  obtain ⟨W₀, hW₀⟩ := h
  have hex : ∃ n, ∃ W, G.IsWalk u W v ∧ W.length = n := ⟨W₀.length, W₀, hW₀, rfl⟩
  obtain ⟨W, hW, hlen⟩ := Nat.find_spec hex
  exact ⟨W, hW, fun W' hW' ↦ hlen ▸ Nat.find_le ⟨W', hW', rfl⟩⟩
theorem IsWalk.isPath_of_minLength (h : G.IsWalk u W v)
    (hmin : ∀ W', G.IsWalk u W' v → W.length ≤ W'.length) : G.IsPath u W v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hW ih =>
    have hmin' : ∀ W', G.IsWalk w W' v → W.length ≤ W'.length := fun W' hW' ↦ by
      have := hmin (e :: W') (.cons hl hW')
      simp only [List.length_cons] at this
      omega
    have hP : G.IsPath w W v := ih hmin'
    refine .cons hl hP fun hmem ↦ ?_
    obtain ⟨T, hT, hTW⟩ := hP.from_visited hmem
    have h₁ : T.length ≤ W.length := (List.subperm_of_subset hT.nodup hTW).length_le
    have h₂ := hmin T hT.isWalk
    simp only [List.length_cons] at h₂
    omega
theorem exists_minLength_isPath (h : G.Reaches u v) :
    ∃ P, G.IsPath u P v ∧ ∀ W, G.IsWalk u W v → P.length ≤ W.length :=
  let ⟨W, hW, hmin⟩ := exists_minLength_isWalk h
  ⟨W, hW.isPath_of_minLength hmin, hmin⟩
theorem Connected.exists_minLength_isPath (h : G.Connected) (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    ∃ P, G.IsPath u P v ∧ ∀ W, G.IsWalk u W v → P.length ≤ W.length :=
  _root_.Graph.exists_minLength_isPath (h.reaches hu hv)
theorem IsWalk.walkVertices_subset_of_deleteVerts (h : (G.deleteVerts S).IsWalk u W v) :
    G.walkVertices u W ⊆ V(G) \ S := by
  intro z hz
  rcases mem_walkVertices_iff.1 hz with rfl | ⟨g, hg, hinc⟩
  · simpa using h.left_mem
  have hgE := h.edge_mem hg
  rw [edgeSet_deleteVerts] at hgE
  obtain ⟨s, t, hst, hs, ht⟩ := hgE
  rcases hinc.eq_or_eq_of_isLink hst with rfl | rfl
  exacts [⟨hst.left_mem, hs⟩, ⟨hst.right_mem, ht⟩]
theorem component_deleteVerts_subset : (G.deleteVerts S).component x ⊆ V(G) \ S := by
  intro z hz
  have := component_subset_vertexSet hz
  rwa [vertexSet_deleteVerts] at this
theorem mem_component_deleteVerts_of_isLink (hp : p ∈ (G.deleteVerts S).component x)
    (hl : G.IsLink e p q) (hq : q ∉ S) : q ∈ (G.deleteVerts S).component x :=
  mem_component_of_isLink hp
    ((deleteVerts_isLink G S).2 ⟨hl, (component_deleteVerts_subset hp).2, hq⟩)
theorem exists_isLink_out_of_component {K : Graph α β} (hKG : K ≤ G)
    (h : K.IsWalk x W v) (hx : x ∈ (G.deleteVerts S).component x) (hv : v ∈ S) :
    ∃ p ∈ (G.deleteVerts S).component x, ∃ g ∈ W, ∃ t ∈ S, K.IsLink g p t := by
  have hvL : v ∉ (G.deleteVerts S).component x := fun hmem ↦
    (component_deleteVerts_subset hmem).2 hv
  obtain ⟨g, hg, s, t, hst, hs, ht⟩ := h.crossing hx hvL
  refine ⟨s, hs, g, hg, t, ?_, hst⟩
  by_contra htS
  exact ht (mem_component_deleteVerts_of_isLink hs (hst.mono hKG) htS)
theorem IsTwoConnected.component_two_neighbors (hG : G.IsTwoConnected) (hS : S ⊆ V(G))
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hx : x ∈ V(G)) (hxS : x ∉ S) :
    ∃ c ∈ S, ∃ d ∈ S, c ≠ d ∧
      (∃ p ∈ (G.deleteVerts S).component x, ∃ g, G.IsLink g p c) ∧
      (∃ q ∈ (G.deleteVerts S).component x, ∃ g, G.IsLink g q d) := by
  have hxD : x ∈ V(G.deleteVerts S) := by rw [vertexSet_deleteVerts]; exact ⟨hx, hxS⟩
  have hxL : x ∈ (G.deleteVerts S).component x := mem_component_self hxD
  obtain ⟨W, hW⟩ := hG.connected.reaches hx (hS ha)
  obtain ⟨p, hp, g, -, c, hc, hgpc⟩ := exists_isLink_out_of_component le_rfl hW hxL ha
  obtain ⟨t, ht, htc⟩ : ∃ t ∈ S, t ≠ c := by
    rcases eq_or_ne a c with rfl | hac
    · exact ⟨b, hb, fun h ↦ hab h.symm⟩
    · exact ⟨a, ha, hac⟩
  have hxc : x ∈ V(G.deleteVerts {c}) :=
    mem_deleteVerts_singleton_of_ne hx fun h ↦ hxS (h ▸ hc)
  have htc' : t ∈ V(G.deleteVerts {c}) := mem_deleteVerts_singleton_of_ne (hS ht) htc
  obtain ⟨W', hW'⟩ := (hG.deleteVerts_connected' c).reaches hxc htc'
  obtain ⟨q, hq, g', -, d, hd, hgqd⟩ :=
    exists_isLink_out_of_component deleteVerts_le hW' hxL ht
  have hdc : d ≠ c := by
    have := ((deleteVerts_isLink G {c}).1 hgqd).2.2
    simpa using this
  exact ⟨c, hc, d, hd, fun h ↦ hdc h.symm, ⟨p, hp, g, hgpc⟩, ⟨q, hq, g', hgqd.mono deleteVerts_le⟩⟩
theorem mem_walkVertices_append_singleton (hy : y ∈ G.walkVertices u (W ++ [e])) :
    y ∈ G.walkVertices u W ∨ G.Inc e y := by
  rcases mem_walkVertices_iff.1 hy with rfl | hcov
  · exact Or.inl mem_walkVertices_self
  rw [coveredVertices_append] at hcov
  rcases hcov with h | ⟨g, hg, hinc⟩
  · exact Or.inl (mem_walkVertices_of_mem_covered h)
  · obtain rfl : g = e := by simpa using hg
    exact Or.inr hinc
theorem IsTwoConnected.exists_path_through_component (hG : G.IsTwoConnected) (hS : S ⊆ V(G))
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hx : x ∈ V(G)) (hxS : x ∉ S) :
    ∃ c ∈ S, ∃ d ∈ S, ∃ P, c ≠ d ∧ G.IsPath c P d ∧
      (∀ y ∈ G.walkVertices c P, y ≠ c → y ≠ d → y ∉ S) ∧
      (∃ y ∈ G.walkVertices c P, y ∉ S) ∧
      ∀ f ∈ P, ∃ y, G.Inc f y ∧ y ∉ S := by
  obtain ⟨c, hc, d, hd, hcd, ⟨p, hp, g, hgpc⟩, ⟨q, hq, g', hgqd⟩⟩ :=
    hG.component_two_neighbors hS ha hb hab hx hxS
  have hpS : p ∉ S := (component_deleteVerts_subset hp).2
  have hqS : q ∉ S := (component_deleteVerts_subset hq).2
  obtain ⟨Q, hQ⟩ := Reaches.exists_isPath (Reaches.trans (Reaches.symm hq) hp)
  have hQvert : G.walkVertices q Q ⊆ V(G) \ S :=
    hQ.isWalk.walkVertices_subset_of_deleteVerts
  have hQG : G.IsPath q Q p := hQ.mono deleteVerts_le
  have hcQ : c ∉ G.walkVertices q Q := fun hmem ↦ (hQvert hmem).2 hc
  have hQc : G.IsPath q (Q ++ [g]) c := hQG.extend_at_target hgpc hcQ
  have hdQc : d ∉ G.walkVertices q (Q ++ [g]) := by
    intro hmem
    rcases mem_walkVertices_append_singleton hmem with hmem' | hinc
    · exact (hQvert hmem').2 hd
    · rcases hinc.eq_or_eq_of_isLink hgpc with rfl | rfl
      exacts [hpS hd, hcd rfl]
  have hpath : G.IsPath d (g' :: (Q ++ [g])) c := .cons hgqd.symm hQc hdQc
  refine ⟨d, hd, c, hc, _, fun h ↦ hcd h.symm, hpath, fun y hy hyd hyc ↦ ?_,
    ⟨q, mem_walkVertices_cons_of_mem hgqd.symm mem_walkVertices_self, hqS⟩, fun f hf ↦ ?_⟩
  ·
    rcases mem_walkVertices_cons hgqd.symm hy with rfl | hy'
    · exact absurd rfl hyd
    rcases mem_walkVertices_append_singleton hy' with hmem | hinc
    · exact (hQvert hmem).2
    · rcases hinc.eq_or_eq_of_isLink hgpc with rfl | rfl
      exacts [hpS, absurd rfl hyc]
  ·
    rcases List.mem_cons.1 hf with rfl | hf'
    · exact ⟨q, hgqd.inc_left, hqS⟩
    rcases List.mem_append.1 hf' with hf' | hf'
    · have hfE := hQ.isWalk.edge_mem hf'
      rw [edgeSet_deleteVerts] at hfE
      obtain ⟨s, t, hst, hs, -⟩ := hfE
      exact ⟨s, hst.inc_left, hs⟩
    · obtain rfl : f = g := by simpa using hf'
      exact ⟨p, hgpc.inc_left, hpS⟩
end Graph
end


-- === MOD: Schoenflies.Graph.PathGraph ===
section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G H P : Graph α β} {u v w x y c : α} {e : β} {W W₁ W₂ : List β}
theorem coveredVertices_anti (hHG : H ≤ G) : H.coveredVertices W ⊆ G.coveredVertices W :=
  fun _ ⟨e, he, y, hy⟩ ↦ ⟨e, he, y, hy.mono hHG⟩
theorem walkVertices_anti (hHG : H ≤ G) : H.walkVertices u W ⊆ G.walkVertices u W :=
  Set.insert_subset_insert (coveredVertices_anti hHG)
theorem IsWalk.avoiding (h : G.IsWalk u W v) (hc : c ∉ G.walkVertices u W) :
    (G.deleteVerts {c}).IsWalk u W v := by
  induction h with
  | @nil x hx =>
    refine .nil ?_
    rw [vertexSet_deleteVerts]
    exact ⟨hx, by rintro (rfl : x = c); exact hc mem_walkVertices_self⟩
  | @cons u w v e W hl _ ih =>
    have hw : w ∈ G.walkVertices u (e :: W) :=
      mem_walkVertices_cons_of_mem hl mem_walkVertices_self
    have hcw : c ∉ G.walkVertices w W := fun h ↦ hc (mem_walkVertices_cons_of_mem hl h)
    refine .cons ?_ (ih hcw)
    rw [deleteVerts_isLink]
    refine ⟨hl, ?_, ?_⟩
    · rintro (rfl : u ∈ ({c} : Set α))
      exact hc mem_walkVertices_self
    · rintro (rfl : w ∈ ({c} : Set α))
      exact hc hw
theorem IsWalk.reverse_walkVertices (h : G.IsWalk u W v) :
    G.walkVertices v W.reverse = G.walkVertices u W := by
  have h₁ : v ∈ G.walkVertices u W := h.target_mem_walkVertices
  have h₂ : u ∈ G.walkVertices v W := by
    have := h.reverse.target_mem_walkVertices
    rwa [walkVertices_reverse] at this
  rw [walkVertices_reverse]
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;>
    rcases mem_walkVertices_iff.1 hy with rfl | hcov
  exacts [h₁, mem_walkVertices_of_mem_covered hcov, h₂, mem_walkVertices_of_mem_covered hcov]
theorem walkVertices_append_subset :
    G.walkVertices u (W₁ ++ W₂) ⊆ G.walkVertices u W₁ ∪ G.walkVertices w W₂ := by
  rintro y hy
  rcases mem_walkVertices_iff.1 hy with rfl | hcov
  · exact Or.inl mem_walkVertices_self
  · rw [coveredVertices_append] at hcov
    exact hcov.imp mem_walkVertices_of_mem_covered mem_walkVertices_of_mem_covered
theorem IsPath.reaches_target_of_ne_source (h : G.IsPath u W v)
    (hx : x ∈ G.walkVertices u W) (hxu : x ≠ u) : (G.deleteVerts {u}).Reaches x v := by
  obtain ⟨-, W₂, -, -, h₂, hback⟩ := h.split hx
  exact ⟨W₂, h₂.isWalk.avoiding (hback.resolve_left hxu)⟩
theorem IsPath.reaches_source_of_ne_target (h : G.IsPath u W v)
    (hx : x ∈ G.walkVertices u W) (hxv : x ≠ v) : (G.deleteVerts {v}).Reaches x u :=
  h.reverse.reaches_target_of_ne_source (by rwa [h.isWalk.reverse_walkVertices]) hxv
theorem IsPath.reaches_an_end (h : G.IsPath u W v) (hx : x ∈ G.walkVertices u W)
    (hxc : x ≠ c) :
    (G.deleteVerts {c}).Reaches x u ∨ (G.deleteVerts {c}).Reaches x v := by
  by_cases hc : c ∈ G.walkVertices u W
  · obtain ⟨W₁, W₂, rfl, h₁, h₂, -⟩ := h.split hc
    rcases walkVertices_append_subset (w := c) hx with hx₁ | hx₂
    · exact Or.inl (h₁.reaches_source_of_ne_target hx₁ hxc)
    · exact Or.inr (h₂.reaches_target_of_ne_source hx₂ hxc)
  ·
    obtain ⟨W₁, W₂, rfl, h₁, -, -⟩ := h.split hx
    refine Or.inl ⟨W₁.reverse, h₁.reverse.isWalk.avoiding ?_⟩
    rw [h₁.isWalk.reverse_walkVertices]
    exact fun hmem ↦ hc (walkVertices_mono (List.subset_append_left _ _) hmem)
public structure IsPathGraph (P : Graph α β) (u : α) (W : List β) (v : α) : Prop where
  isPath : P.IsPath u W v
  edgeSet_eq : E(P) = {e | e ∈ W}
  vertexSet_eq : V(P) = P.walkVertices u W
namespace IsPathGraph
theorem isWalk (h : P.IsPathGraph u W v) : P.IsWalk u W v := h.isPath.isWalk
theorem mem_walkVertices (h : P.IsPathGraph u W v) (hx : x ∈ V(P)) :
    x ∈ P.walkVertices u W := h.vertexSet_eq ▸ hx
theorem mem_vertexSet (h : P.IsPathGraph u W v) (hx : x ∈ P.walkVertices u W) : x ∈ V(P) :=
  h.vertexSet_eq ▸ hx
theorem mem_edgeSet (h : P.IsPathGraph u W v) (he : e ∈ W) : e ∈ E(P) := by
  rw [h.edgeSet_eq]; exact he
theorem mem_list (h : P.IsPathGraph u W v) (he : e ∈ E(P)) : e ∈ W := by
  rw [h.edgeSet_eq] at he; exact he
theorem source_mem (h : P.IsPathGraph u W v) : u ∈ V(P) := h.isPath.left_mem
theorem target_mem (h : P.IsPathGraph u W v) : v ∈ V(P) := h.isPath.right_mem
theorem reverse (h : P.IsPathGraph u W v) : P.IsPathGraph v W.reverse u where
  isPath := h.isPath.reverse
  edgeSet_eq := by rw [h.edgeSet_eq]; ext e; simp
  vertexSet_eq := by rw [h.isWalk.reverse_walkVertices]; exact h.vertexSet_eq
theorem connected (h : P.IsPathGraph u W v) : P.Connected := by
  refine Connected.of_hub h.source_mem fun x hx ↦ ?_
  obtain ⟨W₁, -, -, h₁, -, -⟩ := h.isPath.split (h.mem_walkVertices hx)
  exact ⟨W₁, h₁.isWalk⟩
theorem reaches_an_end (h : P.IsPathGraph u W v) (hx : x ∈ V(P)) (hxc : x ≠ c) :
    (P.deleteVerts {c}).Reaches x u ∨ (P.deleteVerts {c}).Reaches x v :=
  h.isPath.reaches_an_end (h.mem_walkVertices hx) hxc
end IsPathGraph
public def pathGraphOf (G : Graph α β) (u : α) (W : List β) : Graph α β :=
  (G.restrict {e | e ∈ W}).induce (G.walkVertices u W)
@[simp]
theorem pathGraphOf_vertexSet : V(G.pathGraphOf u W) = G.walkVertices u W := rfl
@[simp]
theorem pathGraphOf_isLink :
    (G.pathGraphOf u W).IsLink e x y ↔
      e ∈ W ∧ G.IsLink e x y ∧ x ∈ G.walkVertices u W ∧ y ∈ G.walkVertices u W := by
  simp only [pathGraphOf, induce_isLink, restrict_isLink, mem_setOf_eq]
  tauto
theorem mem_vertexSet_pathGraphOf_self : u ∈ V(G.pathGraphOf u W) := mem_walkVertices_self
theorem pathGraphOf_le (h : G.IsWalk u W v) : G.pathGraphOf u W ≤ G :=
  le_trans (induce_le h.walkVertices_subset) restrict_le
theorem pathGraphOf_edgeSet (h : G.IsWalk u W v) : E(G.pathGraphOf u W) = {e | e ∈ W} := by
  ext f
  rw [edgeSet_eq_setOf_exists_isLink]
  simp only [pathGraphOf_isLink, mem_setOf_eq]
  refine ⟨fun ⟨_, _, hf, _⟩ ↦ hf, fun hf ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (h.edge_mem hf)
  exact ⟨a, b, hf, hab, mem_walkVertices_of_mem_covered ⟨f, hf, hab.inc_left⟩,
    mem_walkVertices_of_mem_covered ⟨f, hf, hab.inc_right⟩⟩
theorem coveredVertices_pathGraphOf :
    (G.pathGraphOf u W).coveredVertices W = G.coveredVertices W := by
  refine Set.Subset.antisymm (fun z ⟨f, hf, y, hy⟩ ↦ ⟨f, hf, y, (pathGraphOf_isLink.1 hy).2.1⟩)
    fun z ⟨f, hf, y, hy⟩ ↦ ?_
  · exact ⟨f, hf, y, pathGraphOf_isLink.2 ⟨hf, hy,
      mem_walkVertices_of_mem_covered ⟨f, hf, hy.inc_left⟩,
      mem_walkVertices_of_mem_covered ⟨f, hf, hy.inc_right⟩⟩⟩
theorem walkVertices_pathGraphOf :
    (G.pathGraphOf u W).walkVertices u W = G.walkVertices u W := by
  rw [walkVertices, walkVertices, coveredVertices_pathGraphOf]
theorem IsWalk.pathGraphOf (h : G.IsWalk u W v) : (G.pathGraphOf u W).IsWalk u W v :=
  h.anti (pathGraphOf_le h) mem_vertexSet_pathGraphOf_self
    fun _ he ↦ (pathGraphOf_edgeSet h) ▸ he
theorem IsPath.pathGraphOf (h : G.IsPath u W v) : (G.pathGraphOf u W).IsPath u W v :=
  h.anti (pathGraphOf_le h.isWalk) mem_vertexSet_pathGraphOf_self
    fun _ he ↦ (pathGraphOf_edgeSet h.isWalk) ▸ he
theorem IsPath.isPathGraph_pathGraphOf (h : G.IsPath u W v) :
    (G.pathGraphOf u W).IsPathGraph u W v where
  isPath := h.pathGraphOf
  edgeSet_eq := pathGraphOf_edgeSet h.isWalk
  vertexSet_eq := by rw [pathGraphOf_vertexSet, walkVertices_pathGraphOf]
theorem walkVertices_cons (hl : G.IsLink e u w) :
    G.walkVertices u (e :: W) = insert u (G.walkVertices w W) := by
  ext x
  constructor
  · intro hx
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ hx']
  · intro hx
    rcases Set.mem_insert_iff.1 hx with rfl | hx'
    exacts [mem_walkVertices_self, mem_walkVertices_cons_of_mem hl hx']
theorem IsWalk.finite_walkVertices (h : G.IsWalk u W v) : (G.walkVertices u W).Finite := by
  induction h with
  | nil => rw [walkVertices_nil]; exact Set.finite_singleton _
  | @cons u w v e W hl _ ih => rw [walkVertices_cons hl]; exact Set.Finite.insert u ih
theorem IsWalk.finite_vertexSet_pathGraphOf (h : G.IsWalk u W v) :
    V(G.pathGraphOf u W).Finite := by
  simpa using h.finite_walkVertices
theorem IsWalk.finite_edgeSet_pathGraphOf (h : G.IsWalk u W v) :
    E(G.pathGraphOf u W).Finite := by
  rw [pathGraphOf_edgeSet h]; exact List.finite_toSet W
end Graph
end


-- === MOD: Schoenflies.Graph.Ear ===
section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G H K P : Graph α β} {a b c s t u v x y z : α} {e f : β}
  {W D : List β}
theorem Reaches.reroute (hV : V(G) ⊆ V(H))
    (hE : ∀ ⦃g p q⦄, G.IsLink g p q → g ≠ e → H.IsLink g p q)
    (hends : ∀ ⦃p q⦄, G.IsLink e p q → H.Reaches p q)
    (h : G.Reaches s t) : H.Reaches s t := by
  obtain ⟨R, hR⟩ := h
  induction hR with
  | nil hx => exact Reaches.refl (hV hx)
  | @cons p w q g R hl _ ih =>
    refine Reaches.trans ?_ ih
    by_cases hg : g = e
    · exact hends (hg ▸ hl)
    · exact Reaches.of_isLink (hE hl hg)
theorem Reaches.across_edge_replacement (hV : V(G.deleteVerts {c}) ⊆ V(H))
    (hl : G.IsLink e u v)
    (hE : ∀ ⦃g p q⦄, (G.deleteVerts {c}).IsLink g p q → g ≠ e → H.IsLink g p q)
    (routed : H.Reaches u v ∨ G.Inc e c)
    (h : (G.deleteVerts {c}).Reaches s t) : H.Reaches s t := by
  refine Reaches.reroute (e := e) hV hE (fun p q hpq ↦ ?_) h
  rw [deleteVerts_isLink] at hpq
  obtain ⟨hpq, hp, hq⟩ := hpq
  have hpc : p ≠ c := fun hh ↦ hp (by simp [hh])
  have hqc : q ≠ c := fun hh ↦ hq (by simp [hh])
  rcases routed with hr | ⟨w, hw⟩
  ·
    rcases hl.eq_and_eq_or_eq_and_eq hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hr, hr.symm]
  ·
    rcases hw.left_eq_or_eq hpq with hh | hh
    exacts [(hpc hh.symm).elim, (hqc hh.symm).elim]
theorem IsTwoConnected.ear (hG : G.IsTwoConnected) (hcompat : G.Compatible P)
    (hP : P.IsPathGraph u W v) (huv : u ≠ v) (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    (G.union P).IsTwoConnected where
  hasThreeVertices := hG.hasThreeVertices.mono (left_le_union G P).vertexSet_mono
  connected := hcompat.union_connected hG.connected hP.connected hu hP.source_mem
  deleteVerts_connected := by
    intro c _
    obtain ⟨z, hzG, hzc⟩ : ∃ z, z ∈ V(G) ∧ z ≠ c := by
      by_cases hcu : u = c
      · exact ⟨v, hv, fun hh ↦ huv (hcu.trans hh.symm)⟩
      · exact ⟨u, hu, hcu⟩
    have hGle : G.deleteVerts {c} ≤ (G.union P).deleteVerts {c} :=
      deleteVerts_mono (left_le_union G P) _
    have hPle : P.deleteVerts {c} ≤ (G.union P).deleteVerts {c} :=
      deleteVerts_mono hcompat.right_le_union _
    have hGc : (G.deleteVerts {c}).Connected := hG.deleteVerts_connected' c
    have key : ∀ x ∈ V(G), x ≠ c → ((G.union P).deleteVerts {c}).Reaches z x := fun x hx hxc ↦
      (hGc.reaches (mem_deleteVerts_singleton_of_ne hzG hzc)
        (mem_deleteVerts_singleton_of_ne hx hxc)).mono hGle
    refine Connected.of_hub (mem_deleteVerts_singleton_of_ne
      ((left_le_union G P).vertexSet_mono hzG) hzc) fun x hx ↦ ?_
    rw [vertexSet_deleteVerts] at hx
    obtain ⟨hxS, hxc⟩ := hx
    have hxc' : x ≠ c := by simpa using hxc
    rcases (hxS : x ∈ V(G) ∪ V(P)) with hxG | hxP
    · exact key x hxG hxc'
    ·
      rcases hP.reaches_an_end hxP hxc' with hr | hr
      · have hune : u ≠ c := by
          have h₂ := hr.right_mem
          rw [vertexSet_deleteVerts] at h₂
          simpa using h₂.2
        exact (key u hu hune).trans (hr.mono hPle).symm
      · have hvne : v ≠ c := by
          have h₂ := hr.right_mem
          rw [vertexSet_deleteVerts] at h₂
          simpa using h₂.2
        exact (key v hv hvne).trans (hr.mono hPle).symm
theorem IsTwoConnected.replace_edge_by_path (hG : G.IsTwoConnected) (hl : G.IsLink e u v)
    (huv : u ≠ v) (hcompat : (G.deleteEdges {e}).Compatible P) (hP : P.IsPathGraph u W v)
    (hnew : ∀ x ∈ V(P), x ≠ u → x ≠ v → x ∉ V(G)) :
    ((G.deleteEdges {e}).union P).IsTwoConnected := by
  set T := G.deleteEdges {e} with hT
  set S := T.union P with hS
  have hTS : T ≤ S := left_le_union T P
  have hPS : P ≤ S := hcompat.right_le_union
  have hVT : V(T) = V(G) := by rw [hT]; simp
  have hu : u ∈ V(G) := hl.left_mem
  have hv : v ∈ V(G) := hl.right_mem
  have hGS : ∀ ⦃g p q⦄, G.IsLink g p q → g ≠ e → S.IsLink g p q := by
    intro g p q hg hge
    refine hTS.isLink_mono (show T.IsLink g p q from ?_)
    rw [hT]
    exact ⟨hg, by simpa using hge⟩
  have hVGS : V(G) ⊆ V(S) := by
    rw [hS, vertexSet_union, hVT]
    exact Set.subset_union_left
  have hPuv : P.Reaches u v := hP.connected.reaches hP.source_mem hP.target_mem
  refine ⟨hG.hasThreeVertices.mono hVGS, ?_, ?_⟩
  · refine Connected.of_hub (hVGS hu) fun x hx ↦ ?_
    rcases (hx : x ∈ V(T) ∪ V(P)) with hxT | hxP
    · refine Reaches.reroute (e := e) hVGS hGS ?_
        (hG.connected.reaches hu (by rwa [hVT] at hxT))
      intro p q hpq
      rcases hl.eq_and_eq_or_eq_and_eq hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hPuv.mono hPS, (hPuv.mono hPS).symm]
    · exact (hP.connected.reaches hP.source_mem hxP).mono hPS
  intro c _
  obtain ⟨z, hzG, hzc⟩ : ∃ z, z ∈ V(G) ∧ z ≠ c := by
    by_cases hcu : u = c
    · exact ⟨v, hv, fun hh ↦ huv (hcu.trans hh.symm)⟩
    · exact ⟨u, hu, hcu⟩
  have hTle : T.deleteVerts {c} ≤ S.deleteVerts {c} := deleteVerts_mono hTS _
  have hPle : P.deleteVerts {c} ≤ S.deleteVerts {c} := deleteVerts_mono hPS _
  have hGc : (G.deleteVerts {c}).Connected := hG.deleteVerts_connected' c
  have routed : (S.deleteVerts {c}).Reaches u v ∨ G.Inc e c := by
    by_cases hcu : c = u
    · exact Or.inr (hcu ▸ hl.inc_left)
    by_cases hcv : c = v
    · exact Or.inr (hcv ▸ hl.inc_right)
    by_cases hcG : c ∈ V(G)
    ·
      have hcP : c ∉ V(P) := fun hh ↦ hnew c hh hcu hcv hcG
      have hreach : (P.deleteVerts {c}).Reaches u v := by
        rw [deleteVerts_singleton_eq_self hcP]; exact hPuv
      exact Or.inl (hreach.mono hPle)
    ·
      have hcT : c ∉ V(T) := by rw [hVT]; exact hcG
      have hreach : (T.deleteVerts {c}).Reaches u v := by
        rw [deleteVerts_singleton_eq_self hcT, hT]
        exact hG.no_bridge hl
      exact Or.inl (hreach.mono hTle)
  have key : ∀ x ∈ V(G), x ≠ c → (S.deleteVerts {c}).Reaches x z := by
    intro x hx hxc
    refine Reaches.across_edge_replacement (e := e) ?_ hl ?_ routed
      (hGc.reaches (mem_deleteVerts_singleton_of_ne hx hxc)
        (mem_deleteVerts_singleton_of_ne hzG hzc))
    · rw [vertexSet_deleteVerts, vertexSet_deleteVerts]
      exact Set.sdiff_subset_sdiff_left hVGS
    · intro g p q hg hge
      rw [deleteVerts_isLink] at hg ⊢
      exact ⟨hGS hg.1 hge, hg.2.1, hg.2.2⟩
  refine Connected.of_hub (mem_deleteVerts_singleton_of_ne (hVGS hzG) hzc) fun x hx ↦ ?_
  rw [vertexSet_deleteVerts] at hx
  obtain ⟨hxS, hxc⟩ := hx
  have hxc' : x ≠ c := by simpa using hxc
  rcases (hxS : x ∈ V(T) ∪ V(P)) with hxT | hxP
  · exact (key x (by rwa [hVT] at hxT) hxc').symm
  · rcases hP.reaches_an_end hxP hxc' with hr | hr
    · have hune : u ≠ c := by
        have h₂ := hr.right_mem
        rw [vertexSet_deleteVerts] at h₂
        simpa using h₂.2
      exact (key u hu hune).symm.trans (hr.mono hPle).symm
    · have hvne : v ≠ c := by
        have h₂ := hr.right_mem
        rw [vertexSet_deleteVerts] at h₂
        simpa using h₂.2
      exact (key v hv hvne).symm.trans (hr.mono hPle).symm
theorem IsTwoConnected.ear_exists (hG : G.IsTwoConnected) (hK : K.IsTwoConnected) (hKG : K ≤ G)
    (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (hproper : (∃ x ∈ V(G), x ∉ V(K)) ∨ (∃ g ∈ E(G), g ∉ E(K))) :
    ∃ a b D g, G.IsPath a D b ∧ a ≠ b ∧ a ∈ V(K) ∧ b ∈ V(K) ∧ g ∈ D ∧ g ∉ E(K) := by
  by_cases hout : ∃ x ∈ V(G), x ∉ V(K)
  · obtain ⟨o, hoG, hoK⟩ := hout
    obtain ⟨anchor, hanchor⟩ := hK.connected.nonempty
    obtain ⟨R, hR⟩ := hG.connected.reaches (hKG.vertexSet_mono hanchor) hoG
    obtain ⟨g, hgR, p, q, hlpq, hpK, hqK⟩ := hR.crossing hanchor hoK
    have hpq : p ≠ q := fun hh ↦ hqK (hh ▸ hpK)
    obtain ⟨b, hbK, hbp, -⟩ := hK.hasThreeVertices.exists_ne_ne p p
    have hqG : q ∈ V(G) := hlpq.right_mem
    have hbG : b ∈ V(G) := hKG.vertexSet_mono hbK
    obtain ⟨D, hD⟩ := ((hG.deleteVerts_connected' p).reaches
      (mem_deleteVerts_singleton_of_ne hqG (Ne.symm hpq))
      (mem_deleteVerts_singleton_of_ne hbG hbp)).exists_isPath
    have hfresh : p ∉ G.walkVertices q D := by
      rintro hmem
      rcases mem_walkVertices_iff.1 hmem with rfl | ⟨g', hg', hinc⟩
      · exact hpq rfl
      · exact hD.isWalk.notMem_of_inc_of_deleteVerts hinc hg'
    refine ⟨p, b, g :: D, g, .cons hlpq (hD.mono deleteVerts_le) hfresh, Ne.symm hbp, hpK,
      hbK, List.mem_cons_self, fun hgK ↦ ?_⟩
    exact hqK ((hKG.isLink_iff hgK).2 hlpq).right_mem
  ·
    push Not at hout
    obtain ⟨g, hgG, hgK⟩ := hproper.resolve_left (by rintro ⟨x, hx, hx'⟩; exact hx' (hout x hx))
    obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet hgG
    have hne : p ≠ q := by rintro rfl; exact hnl hpq
    exact ⟨p, q, [g], g, .single hpq hne, hne, hout p hpq.left_mem, hout q hpq.right_mem,
      List.mem_cons_self, hgK⟩
theorem IsTwoConnected.grows_by_ear (hG : G.IsTwoConnected) (hK : K.IsTwoConnected)
    (hKG : K ≤ G) (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (hproper : (∃ x ∈ V(G), x ∉ V(K)) ∨ (∃ g ∈ E(G), g ∉ E(K))) :
    ∃ B : Graph α β, B.IsTwoConnected ∧ K ≤ B ∧ B ≤ G ∧ ∃ g ∈ E(B), g ∉ E(K) := by
  obtain ⟨a, b, D, g, hpath, hab, haK, hbK, hgD, hgK⟩ := hG.ear_exists hK hKG hnl hproper
  have hearle : G.pathGraphOf a D ≤ G := pathGraphOf_le hpath.isWalk
  have hearP : (G.pathGraphOf a D).IsPathGraph a D b := hpath.isPathGraph_pathGraphOf
  exact ⟨K.union (G.pathGraphOf a D),
    hK.ear (Compatible.of_le_le hKG hearle) hearP hab haK hbK,
    left_le_union _ _, union_le hKG hearle, g,
    Set.mem_union_right _ (hearP.mem_edgeSet hgD), hgK⟩
end Graph
end


-- === MOD: Schoenflies.Graph.Tree ===
section
open Set
open scoped Graph
variable {α β : Type*} {G H : Graph α β} {u v w x y : α} {e f : β} {P W : List β}
namespace Graph
public def IsTree (G : Graph α β) : Prop := G.Connected ∧ G.IsAcyclic
theorem IsTree.connected (h : G.IsTree) : G.Connected := h.1
theorem IsTree.isAcyclic (h : G.IsTree) : G.IsAcyclic := h.2
theorem isTree_iff : G.IsTree ↔ G.Connected ∧ G.IsAcyclic := Iff.rfl
theorem IsWalk.exists_inc_source (h : G.IsWalk u W v) (hW : W ≠ []) : ∃ e ∈ W, G.Inc e u := by
  cases h with
  | nil => exact absurd rfl hW
  | cons hl _ => exact ⟨_, List.mem_cons_self, hl.inc_left⟩
theorem IsPath.ne_nil (h : G.IsPath u P v) (huv : u ≠ v) : P ≠ [] := by
  rintro rfl
  exact huv h.isWalk.eq_of_nil
theorem Connected.degree_pos [G.Finite] (hG : G.Connected) (h2 : 2 ≤ V(G).ncard)
    (hx : x ∈ V(G)) : 0 < G.degree x := by
  obtain ⟨b, hb, hbx⟩ := Set.exists_ne_of_one_lt_ncard (s := V(G)) (by omega) x
  obtain ⟨R, hR⟩ := hG.exists_isPath hx hb
  obtain ⟨e, -, hinc⟩ := hR.isWalk.exists_inc_source (hR.ne_nil (Ne.symm hbx))
  exact degree_pos_of_inc hinc
theorem IsPath.eq_head_of_inc_source (h : G.IsPath u (e :: W) v) (hf : f ∈ e :: W)
    (hinc : G.Inc f u) : f = e := by
  cases h with
  | cons hl hW hfresh =>
    rcases List.mem_cons.1 hf with rfl | hf
    · rfl
    · exact absurd (mem_walkVertices_of_mem_covered ⟨f, hf, hinc⟩) hfresh
theorem IsPath.inc_source_unique (h : G.IsPath u P v) (hf : f ∈ P) (he : e ∈ P)
    (hfi : G.Inc f u) (hei : G.Inc e u) : f = e := by
  cases P with
  | nil => simp at hf
  | cons a t => rw [h.eq_head_of_inc_source hf hfi, h.eq_head_of_inc_source he hei]
theorem IsPath.length_le_ncard_edgeSet [G.Finite] (h : G.IsPath u P v) :
    P.length ≤ E(G).ncard := by
  classical
  have hsub : P.toFinset ⊆ G.edgeFinset := fun f hf ↦
    mem_edgeFinset.2 (h.edge_mem (List.mem_toFinset.1 hf))
  calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup h.nodup).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
    _ = E(G).ncard := card_edgeFinset
theorem exists_longest_path [G.Finite] (hu : u ∈ V(G)) :
    ∃ x y Q, G.IsPath x Q y ∧ ∀ x' y' (Q' : List β), G.IsPath x' Q' y' → Q'.length ≤ Q.length := by
  classical
  set p : ℕ → Prop :=
    fun n ↦ ∃ (x : α) (y : α) (Q : List β), G.IsPath x Q y ∧ Q.length = n with hp
  have hp0 : p 0 := ⟨u, u, [], .nil hu, rfl⟩
  obtain ⟨x, y, Q, hQ, hQlen⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le E(G).ncard) hp0
  refine ⟨x, y, Q, hQ, fun x' y' Q' hQ' ↦ ?_⟩
  have hle := Nat.le_findGreatest (P := p) hQ'.length_le_ncard_edgeSet ⟨x', y', Q', hQ', rfl⟩
  omega
theorem IsAcyclic.longest_path_source_edge (hac : G.IsAcyclic) (hP : G.IsPath u P v)
    (hlong : ∀ x' y' (Q : List β), G.IsPath x' Q y' → Q.length ≤ P.length)
    (hinc : G.Inc e u) : e ∈ P := by
  obtain ⟨z, hl⟩ := hinc
  by_cases hz : z ∈ G.walkVertices u P
  · exact hac.mem_of_isLink_of_mem_walkVertices hP hl hz
  · have hlt := hlong z v (e :: P) (.cons hl.symm hP hz)
    rw [List.length_cons] at hlt
    omega
theorem IsAcyclic.longest_path_source_is_leaf [G.Finite] (hac : G.IsAcyclic)
    (hP : G.IsPath u P v)
    (hlong : ∀ x' y' (Q : List β), G.IsPath x' Q y' → Q.length ≤ P.length)
    (hinc : G.Inc e u) : G.IsLeaf u := by
  refine isLeaf_of_isNonloopAt hinc.vertex_mem (fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ hinc⟩)
    (hinc.isLoopAt_or_isNonloopAt.resolve_left (hac.not_isLoopAt e u))
  exact hP.inc_source_unique (hac.longest_path_source_edge hP hlong hg)
    (hac.longest_path_source_edge hP hlong hinc) hg hinc
theorem IsAcyclic.longest_path_target_is_leaf [G.Finite] (hac : G.IsAcyclic)
    (hP : G.IsPath u P v)
    (hlong : ∀ x' y' (Q : List β), G.IsPath x' Q y' → Q.length ≤ P.length)
    (hinc : G.Inc e v) : G.IsLeaf v := by
  refine hac.longest_path_source_is_leaf hP.reverse (fun x' y' Q hQ ↦ ?_) hinc
  rw [List.length_reverse]
  exact hlong x' y' Q hQ
theorem IsTree.has_leaf [G.Finite] (hT : G.IsTree) (h2 : 2 ≤ V(G).ncard) :
    ∃ x, G.IsLeaf x := by
  obtain ⟨a, ha⟩ := hT.connected.nonempty
  obtain ⟨b, hb, hba⟩ := Set.exists_ne_of_one_lt_ncard (s := V(G)) (by omega) a
  obtain ⟨x, y, Q, hQ, hlong⟩ := exists_longest_path ha
  obtain ⟨R, hR⟩ := hT.connected.exists_isPath ha hb
  have hRpos : 1 ≤ R.length := List.length_pos_iff.2 (hR.ne_nil (Ne.symm hba))
  have hQne : Q ≠ [] := by
    intro hQnil
    have hle := hlong a b R hR
    rw [hQnil, List.length_nil] at hle
    omega
  obtain ⟨e, -, hinc⟩ := hQ.isWalk.exists_inc_source hQne
  exact ⟨x, hT.isAcyclic.longest_path_source_is_leaf hQ hlong hinc⟩
theorem IsLeaf.path_avoids [G.Finite] (hx : G.IsLeaf x) (hP : G.IsPath u P v) :
    u ≠ x → v ≠ x → x ∉ G.walkVertices u P := by
  induction hP with
  | nil hy =>
    intro hu _ hmem
    rw [walkVertices_nil] at hmem
    exact hu hmem.symm
  | @cons a w b e W hl hW hfresh ih =>
    intro ha hb hmem
    rcases mem_walkVertices_cons hl hmem with rfl | hmem'
    · exact ha rfl
    by_cases hwx : w = x
    ·
      subst hwx
      have hWne : W ≠ [] := hW.ne_nil (Ne.symm hb)
      obtain ⟨g, hg, hginc⟩ := hW.isWalk.exists_inc_source hWne
      obtain ⟨e', -, huniq⟩ := hx.existsUnique_inc
      have hge : g = e := (huniq g hginc).trans (huniq e hl.inc_right).symm
      exact hfresh (mem_walkVertices_of_mem_covered ⟨e, hge ▸ hg, hl.inc_left⟩)
    · exact ih hwx hb hmem'
theorem IsWalk.deleteVerts {X : Set α} (h : G.IsWalk u W v)
    (hX : ∀ z ∈ G.walkVertices u W, z ∉ X) : (G.deleteVerts X).IsWalk u W v := by
  refine h.anti deleteVerts_le ?_ fun g hg ↦ ?_
  · exact ⟨h.left_mem, hX u mem_walkVertices_self⟩
  · obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet (h.edge_mem hg)
    simp only [edgeSet_deleteVerts, Set.mem_setOf_eq]
    exact ⟨p, q, hpq, hX p (mem_walkVertices_of_mem_covered ⟨g, hg, hpq.inc_left⟩),
      hX q (mem_walkVertices_of_mem_covered ⟨g, hg, hpq.inc_right⟩)⟩
theorem edgeSet_deleteVerts_singleton (G : Graph α β) (x : α) :
    E(G.deleteVerts {x}) = E(G) \ G.incidenceSet x := by
  ext g
  simp only [edgeSet_deleteVerts, Set.mem_setOf_eq, Set.mem_sdiff, mem_incidenceSet,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨p, q, hpq, hp, hq⟩ ↦ ⟨hpq.edge_mem, fun hinc ↦ ?_⟩, fun ⟨hg, hninc⟩ ↦ ?_⟩
  · rcases hinc.eq_or_eq_of_isLink hpq with rfl | rfl
    exacts [hp rfl, hq rfl]
  · obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet hg
    exact ⟨p, q, hpq, fun h ↦ hninc (h ▸ hpq.inc_left), fun h ↦ hninc (h ▸ hpq.inc_right)⟩
theorem IsTree.delete_leaf [G.Finite] (hT : G.IsTree) (hx : G.IsLeaf x) (h2 : 2 ≤ V(G).ncard) :
    (G.deleteVerts {x}).IsTree := by
  refine ⟨⟨?_, fun a ha b hb ↦ ?_⟩, hT.isAcyclic.anti deleteVerts_le⟩
  · obtain ⟨c, hc, hcx⟩ := Set.exists_ne_of_one_lt_ncard (s := V(G)) (by omega) x
    exact ⟨c, by rw [vertexSet_deleteVerts]; exact ⟨hc, by simpa using hcx⟩⟩
  · rw [vertexSet_deleteVerts] at ha hb
    obtain ⟨R, hR⟩ := hT.connected.exists_isPath ha.1 hb.1
    have havoid := hx.path_avoids hR (by simpa using ha.2) (by simpa using hb.2)
    exact ⟨R, hR.isWalk.deleteVerts fun z hz hzX ↦ havoid (Set.mem_singleton_iff.1 hzX ▸ hz)⟩
private theorem isTree_edge_count_aux :
    ∀ (n : ℕ) (G : Graph α β), G.Finite → V(G).ncard ≤ n → G.IsTree →
      E(G).ncard + 1 = V(G).ncard := by
  intro n
  induction n with
  | zero =>
    intro G hfin hle hT
    haveI := hfin
    obtain ⟨a, ha⟩ := hT.connected.nonempty
    have := (Set.ncard_pos (finite_vertexSet G)).2 ⟨a, ha⟩
    omega
  | succ n ih =>
    intro G hfin hle hT
    haveI := hfin
    by_cases h2 : 2 ≤ V(G).ncard
    · obtain ⟨x, hx⟩ := hT.has_leaf h2
      haveI : (G.deleteVerts {x}).Finite := Finite.of_le deleteVerts_le
      have hT' : (G.deleteVerts {x}).IsTree := hT.delete_leaf hx h2
      have hV : V(G.deleteVerts {x}).ncard = V(G).ncard - 1 := by
        rw [vertexSet_deleteVerts, Set.ncard_sdiff_singleton_of_mem hx.mem_vertexSet]
      obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.1 hx.ncard_incidenceSet
      have he₀G : e₀ ∈ E(G) :=
        G.incidenceSet_subset_edgeSet x (he₀ ▸ Set.mem_singleton e₀)
      have hE : E(G.deleteVerts {x}).ncard = E(G).ncard - 1 := by
        rw [edgeSet_deleteVerts_singleton, he₀, Set.ncard_sdiff_singleton_of_mem he₀G]
      have hEpos := (Set.ncard_pos (finite_edgeSet G)).2 ⟨e₀, he₀G⟩
      have := ih _ inferInstance (by omega) hT'
      omega
    ·
      obtain ⟨a, ha⟩ := hT.connected.nonempty
      have hpos := (Set.ncard_pos (finite_vertexSet G)).2 ⟨a, ha⟩
      have hV1 : V(G).ncard = 1 := by omega
      obtain ⟨c, hVc⟩ := Set.ncard_eq_one.1 hV1
      have hE : E(G).ncard = 0 := by
        refine (Set.ncard_eq_zero (finite_edgeSet G)).2 (Set.eq_empty_iff_forall_notMem.2 ?_)
        intro g hg
        obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet hg
        have hp : p = c := by have := hpq.left_mem; rw [hVc] at this; exact this
        have hq : q = c := by have := hpq.right_mem; rw [hVc] at this; exact this
        rw [hp, hq] at hpq
        exact hT.isAcyclic.not_isLoopAt g c hpq
      omega
theorem IsTree.edge_count [G.Finite] (hT : G.IsTree) : E(G).ncard + 1 = V(G).ncard :=
  isTree_edge_count_aux V(G).ncard G inferInstance le_rfl hT
theorem IsTree.three_leaves [G.Finite] (hT : G.IsTree)
    (hleaves : {z | G.IsLeaf z}.ncard = 3) :
    ∃ x ∈ V(G), G.degree x = 3 ∧ ∀ z ∈ V(G), z ≠ x → G.degree z ≤ 2 := by
  classical
  set L : Finset α := G.vertexFinset.filter (fun z ↦ G.degree z = 1) with hL
  set I : Finset α := G.vertexFinset.filter (fun z ↦ ¬ G.degree z = 1) with hI
  have hcoe : (L : Set α) = {z | G.IsLeaf z} := by
    ext z
    simp [hL, isLeaf_iff]
  have hLcard : L.card = 3 := by rw [← Set.ncard_coe_finset, hcoe]; exact hleaves
  have h2 : 2 ≤ V(G).ncard := by
    have := Finset.card_le_card (Finset.filter_subset (fun z ↦ G.degree z = 1) G.vertexFinset)
    rw [hLcard, card_vertexFinset] at this
    omega
  have hsumL : ∑ z ∈ L, G.degree z = 3 := by
    rw [Finset.sum_congr rfl fun z hz ↦ (Finset.mem_filter.1 hz).2, Finset.sum_const, hLcard]
    simp
  have hdeg2 : ∀ z ∈ I, 2 ≤ G.degree z := by
    intro z hz
    obtain ⟨hzV, hzd⟩ := Finset.mem_filter.1 hz
    have := hT.connected.degree_pos h2 (mem_vertexFinset.1 hzV)
    omega
  have hsumI : ∑ z ∈ I, G.degree z = 2 * I.card + ∑ z ∈ I, (G.degree z - 2) := by
    rw [Finset.sum_congr rfl fun z hz ↦ (Nat.add_sub_cancel' (hdeg2 z hz)).symm,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit : ∑ z ∈ L, G.degree z + ∑ z ∈ I, G.degree z = 2 * E(G).ncard := by
    rw [hL, hI, Finset.sum_filter_add_sum_filter_not]
    exact G.sum_degree_eq_two_mul_ncard_edgeSet
  have hcards : L.card + I.card = V(G).ncard := by
    rw [hL, hI, Finset.card_filter_add_card_filter_not, card_vertexFinset]
  have hexcess : ∑ z ∈ I, (G.degree z - 2) = 1 := by
    have hedges := hT.edge_count
    omega
  obtain ⟨x, hxI, hxne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hexcess]; exact one_ne_zero)
  have hrest : ∑ z ∈ I.erase x, (G.degree z - 2) + (G.degree x - 2) = 1 := by
    rw [Finset.sum_erase_add _ _ hxI]; exact hexcess
  have hx3 : G.degree x = 3 := by
    have := hdeg2 x hxI
    omega
  refine ⟨x, mem_vertexFinset.1 (Finset.mem_filter.1 hxI).1, hx3, fun z hz hzx ↦ ?_⟩
  by_cases hzL : G.degree z = 1
  · omega
  · have hzI : z ∈ I := Finset.mem_filter.2 ⟨mem_vertexFinset.2 hz, hzL⟩
    have hze : z ∈ I.erase x := Finset.mem_erase.2 ⟨hzx, hzI⟩
    have hzero : ∑ z ∈ I.erase x, (G.degree z - 2) = 0 := by omega
    have := (Finset.sum_eq_zero_iff.1 hzero) z hze
    have := hdeg2 z hzI
    omega
end Graph
end


-- === MOD: Schoenflies.Graph.RelativeEar ===
section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G K B : Graph α β} {a b x y : α} {e f : β} {D : List β}
theorem mem_vertexSet_of_inc_of_mem_edgeSet (hKG : K ≤ G) (hf : f ∈ E(K)) (h : G.Inc f y) :
    y ∈ V(K) :=
  ((hKG.inc_congr hf).2 h).vertex_mem
theorem eq_of_le_of_subset_subset (hKG : K ≤ G) (hV : V(G) ⊆ V(K)) (hE : E(G) ⊆ E(K)) :
    K = G :=
  le_antisymm hKG ((Compatible.of_ge hKG).le_iff.2 ⟨hV, hE⟩)
theorem IsTwoConnected.relative_ear_exists (hG : G.IsTwoConnected) (hK : K.IsTwoConnected)
    (hKG : K ≤ G) (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (hproper : (∃ x ∈ V(G), x ∉ V(K)) ∨ (∃ g ∈ E(G), g ∉ E(K))) :
    ∃ a b D, G.IsPath a D b ∧ a ≠ b ∧ a ∈ V(K) ∧ b ∈ V(K) ∧ D ≠ [] ∧
      (∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(K)) ∧ (∀ g ∈ D, g ∉ E(K)) := by
  by_cases hout : ∃ x ∈ V(G), x ∉ V(K)
  · obtain ⟨x, hxG, hxK⟩ := hout
    obtain ⟨p, hp, q, hq, -, -, hpq, -, -⟩ := hK.hasThreeVertices
    obtain ⟨a, ha, b, hb, D, hab, hpath, hint, -, hedge⟩ :=
      hG.exists_path_through_component hKG.vertexSet_mono hp hq hpq hxG hxK
    refine ⟨a, b, D, hpath, hab, ha, hb, hpath.ne_nil hab, hint, fun f hf hfK ↦ ?_⟩
    obtain ⟨y, hy, hyK⟩ := hedge f hf
    exact hyK (mem_vertexSet_of_inc_of_mem_edgeSet hKG hfK hy)
  ·
    push Not at hout
    obtain ⟨f, hfG, hfK⟩ := hproper.resolve_left (by rintro ⟨x, hx, hx'⟩; exact hx' (hout x hx))
    obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet hfG
    have hne : p ≠ q := by rintro rfl; exact hnl hpq
    refine ⟨p, q, [f], .single hpq hne, hne, hout p hpq.left_mem, hout q hpq.right_mem,
      by simp, fun y hy hyp hyq ↦ ?_, fun g hg ↦ ?_⟩
    ·
      rw [walkVertices_cons hpq, walkVertices_nil] at hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      exacts [absurd rfl hyp, absurd rfl hyq]
    · obtain rfl : g = f := by simpa using hg
      exact hfK
theorem IsTwoConnected.relative_grows_by_ear (hG : G.IsTwoConnected) (hK : K.IsTwoConnected)
    (hKG : K ≤ G) (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (hproper : (∃ x ∈ V(G), x ∉ V(K)) ∨ (∃ g ∈ E(G), g ∉ E(K))) :
    ∃ a b D, G.IsPath a D b ∧ a ≠ b ∧ a ∈ V(K) ∧ b ∈ V(K) ∧
      (∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(K)) ∧
      (K.union (G.pathGraphOf a D)).IsTwoConnected ∧
      K ≤ K.union (G.pathGraphOf a D) ∧ K.union (G.pathGraphOf a D) ≤ G ∧
      ∃ g ∈ E(K.union (G.pathGraphOf a D)), g ∉ E(K) := by
  obtain ⟨a, b, D, hpath, hab, ha, hb, hDne, hint, hnew⟩ :=
    hG.relative_ear_exists hK hKG hnl hproper
  have hearle : G.pathGraphOf a D ≤ G := pathGraphOf_le hpath.isWalk
  have hearP : (G.pathGraphOf a D).IsPathGraph a D b := hpath.isPathGraph_pathGraphOf
  obtain ⟨g, hgD⟩ : ∃ g, g ∈ D := by
    cases D with
    | nil => exact absurd rfl hDne
    | cons g t => exact ⟨g, List.mem_cons_self⟩
  exact ⟨a, b, D, hpath, hab, ha, hb, hint,
    hK.ear (Compatible.of_le_le hKG hearle) hearP hab ha hb,
    left_le_union _ _, union_le hKG hearle,
    g, Set.mem_union_right _ (hearP.mem_edgeSet hgD), hnew g hgD⟩
@[simp]
theorem vertexSet_union_pathGraphOf (B G : Graph α β) (a : α) (D : List β) :
    V(B.union (G.pathGraphOf a D)) = V(B) ∪ G.walkVertices a D := rfl
theorem edgeSet_union_pathGraphOf (h : G.IsWalk a D b) :
    E(B.union (G.pathGraphOf a D)) = E(B) ∪ {e | e ∈ D} := by
  rw [edgeSet_union, pathGraphOf_edgeSet h]
theorem IsTwoConnected.ear_decomposition {motive : Graph α β → Prop} [G.Finite]
    (hG : G.IsTwoConnected) (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (hK : K.IsTwoConnected) (hKG : K ≤ G) (base : motive K)
    (step : ∀ (B : Graph α β) (a b : α) (D : List β), B.IsTwoConnected → K ≤ B → B ≤ G →
      motive B → G.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
      (∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
      motive (B.union (G.pathGraphOf a D))) :
    motive G := by
  have hstep : ∀ B : Graph α β, B ≠ G → B.IsTwoConnected → K ≤ B → B ≤ G → motive B →
      ∃ B' : Graph α β, B'.IsTwoConnected ∧ K ≤ B' ∧ B' ≤ G ∧ motive B' ∧
        (E(G) \ E(B')).ncard < (E(G) \ E(B)).ncard := by
    intro B hBne hB hKB hBG hmot
    have hproper : (∃ x ∈ V(G), x ∉ V(B)) ∨ (∃ g ∈ E(G), g ∉ E(B)) := by
      by_contra hcon
      push Not at hcon
      exact hBne (eq_of_le_of_subset_subset hBG (fun x hx ↦ hcon.1 x hx) fun g hg ↦ hcon.2 g hg)
    obtain ⟨a, b, D, hpath, hab, ha, hb, hint, hB'two, hBB', hB'G, g, hgB', hgB⟩ :=
      hG.relative_grows_by_ear hB hBG hnl hproper
    refine ⟨_, hB'two, hKB.trans hBB', hB'G,
      step B a b D hB hKB hBG hmot hpath hab ha hb hint, ?_⟩
    refine Set.ncard_lt_ncard ⟨fun f hf ↦ ⟨hf.1, fun hfB ↦ hf.2 (hBB'.edgeSet_mono hfB)⟩, ?_⟩
      ((finite_edgeSet G).subset sdiff_subset)
    exact fun hcon ↦ (hcon ⟨hB'G.edgeSet_mono hgB', hgB⟩).2 hgB'
  have key : ∀ n, ∀ B : Graph α β, (E(G) \ E(B)).ncard ≤ n → B.IsTwoConnected → K ≤ B →
      B ≤ G → motive B → motive G := by
    intro n
    induction n with
    | zero =>
      intro B hcard hB hKB hBG hmot
      by_cases hBne : B = G
      · exact hBne ▸ hmot
      ·
        obtain ⟨B', -, -, -, -, hlt⟩ := hstep B hBne hB hKB hBG hmot
        exact absurd (Nat.lt_of_lt_of_le hlt hcard) (Nat.not_lt_zero _)
    | succ n ih =>
      intro B hcard hB hKB hBG hmot
      by_cases hBne : B = G
      · exact hBne ▸ hmot
      · obtain ⟨B', hB', hKB', hB'G, hmot', hlt⟩ := hstep B hBne hB hKB hBG hmot
        exact ih B' (by omega) hB' hKB' hB'G hmot'
  exact key _ K le_rfl hK le_rfl hKG base
end Graph
end


-- === MOD: Schoenflies.FaceCycles ===
section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G H K B : Graph α β} {u v w x y z c : α} {e f g : β} {D W : List β}
theorem IsTwoConnected.exists_adj_ne (h : G.IsTwoConnected)
    (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x) (hv : v ∈ V(G)) (w : α) :
    ∃ x, G.Adj v x ∧ x ≠ w := by
  rcases eq_or_ne v w with rfl | hvw
  ·
    obtain ⟨z, hz, hzv, -⟩ := h.hasThreeVertices.exists_ne_ne v v
    obtain ⟨T, hT⟩ := h.connected.reaches hv hz
    cases hT with
    | nil => exact absurd rfl hzv
    | @cons _ y _ g _ hl _ => exact ⟨y, ⟨g, hl⟩, fun hh ↦ hnl (hh ▸ hl)⟩
  ·
    obtain ⟨z, hz, hzv, hzw⟩ := h.hasThreeVertices.exists_ne_ne v w
    obtain ⟨T, hT⟩ := (h.deleteVerts_connected' w).reaches
      (mem_deleteVerts_singleton_of_ne hv hvw) (mem_deleteVerts_singleton_of_ne hz hzw)
    cases hT with
    | nil => exact absurd rfl (Ne.symm hzv)
    | @cons _ y _ g _ hl _ =>
      exact ⟨y, ⟨g, hl.mono deleteVerts_le⟩, (mem_deleteVerts_singleton.1 hl.right_mem).2⟩
theorem IsPath.eq_nil_of_eq (h : G.IsPath u W u) : W = [] := by
  cases h with
  | nil => rfl
  | cons _ hT hfresh => exact absurd hT.target_mem_walkVertices hfresh
public structure IsLongCycle (G : Graph α β) (e : β) (u v : α) (D : List β) (w : α) : Prop where
  isCycle : G.IsCycleThrough e u v D
  mem : w ∈ G.walkVertices u D
  ne_left : w ≠ u
  ne_right : w ≠ v
namespace IsLongCycle
variable (h : G.IsLongCycle e u v D w)
include h
theorem isLink : G.IsLink e u v := h.isCycle.isLink
theorem isPath : G.IsPath u D v := h.isCycle.isPath
theorem notMem : e ∉ D := h.isCycle.notMem
theorem ne : u ≠ v := by
  rintro rfl
  have hnil : D = [] := h.isPath.eq_nil_of_eq
  have hmem := h.mem
  rw [hnil, walkVertices_nil] at hmem
  exact h.ne_left hmem
end IsLongCycle
theorem IsTwoConnected.exists_long_cycle [G.Finite] (h : G.IsTwoConnected)
    (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x) :
    ∃ g u x D w, G.IsLongCycle g u x D w := by
  obtain ⟨p, hp, -⟩ := h.hasThreeVertices
  obtain ⟨u, v, W, hpath, hmax⟩ := exists_longest_path hp
  obtain ⟨f, W', rfl⟩ : ∃ f W', W = f :: W' := by
    cases hW : W with
    | cons f W' => exact ⟨f, W', rfl⟩
    | nil =>
      obtain ⟨y, ⟨g, hl⟩, hyu⟩ := h.exists_adj_ne hnl hpath.left_mem u
      have hle := hmax _ _ _ (IsPath.single hl.symm hyu)
      rw [hW] at hle
      simp at hle
  obtain ⟨w₀, hl₀, hpath', hfresh⟩ : ∃ w₀, G.IsLink f u w₀ ∧ G.IsPath w₀ W' v ∧
      u ∉ G.walkVertices w₀ W' := by
    cases hpath with
    | cons hl hW hfr => exact ⟨_, hl, hW, hfr⟩
  obtain ⟨x, ⟨g, hlg⟩, hxw₀⟩ := h.exists_adj_ne hnl hpath.left_mem w₀
  have hxu : x ≠ u := fun hh ↦ hnl (hh ▸ hlg)
  have hxW : x ∈ G.walkVertices u (f :: W') := by
    by_contra hx
    have hle := hmax _ _ _ (IsPath.cons hlg.symm hpath hx)
    simp at hle
  obtain ⟨W₁, W₂, hsplit, h₁, -, -⟩ := hpath.split hxW
  have hW₁sub : W₁ ⊆ f :: W' := hsplit ▸ List.subset_append_left _ _
  have hgW₁ : g ∉ W₁ := by
    intro hg
    rcases List.mem_cons.1 (hW₁sub hg) with rfl | hg'
    · exact hxw₀ (hlg.right_unique hl₀)
    · exact hfresh (mem_walkVertices_of_mem_covered ⟨g, hg', hlg.inc_left⟩)
  have hfW₁ : f ∈ W₁ := by
    rcases W₁ with _ | ⟨a, T⟩
    · exact absurd h₁.isWalk.eq_of_nil (Ne.symm hxu)
    · obtain ⟨rfl, -⟩ : f = a ∧ W' = T ++ W₂ := by simpa using hsplit
      exact List.mem_cons_self
  exact ⟨g, u, x, W₁, w₀, ⟨hlg, h₁, hgW₁⟩,
    mem_walkVertices_of_mem_covered ⟨f, hfW₁, hl₀.inc_right⟩,
    fun hh ↦ hnl (hh ▸ hl₀), Ne.symm hxw₀⟩
theorem pathGraphOf_mono (h : W ⊆ D) : G.pathGraphOf u W ≤ G.pathGraphOf u D where
  vertexSet_mono := by
    simpa only [pathGraphOf_vertexSet] using walkVertices_mono (u := u) h
  isLink_mono := by
    intro f x y hl
    obtain ⟨hf, hxy, hx, hy⟩ := pathGraphOf_isLink.1 hl
    exact pathGraphOf_isLink.2
      ⟨h hf, hxy, walkVertices_mono h hx, walkVertices_mono h hy⟩
public def cycleGraph (G : Graph α β) (u : α) (e : β) (D : List β) : Graph α β :=
  G.pathGraphOf u (D ++ [e])
theorem pathGraphOf_le_cycleGraph : G.pathGraphOf u D ≤ G.cycleGraph u e D :=
  pathGraphOf_mono (List.subset_append_left _ _)
namespace IsCycleThrough
variable (hc : G.IsCycleThrough e u v D)
include hc
theorem isWalk_round : G.IsWalk u (D ++ [e]) u :=
  hc.isPath.isWalk.append (IsWalk.single hc.isLink.symm)
theorem walkVertices_round : G.walkVertices u (D ++ [e]) = G.walkVertices u D := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (walkVertices_mono (List.subset_append_left _ _))
  rcases mem_walkVertices_iff.1 hy with rfl | hcov
  · exact mem_walkVertices_self
  rw [coveredVertices_append] at hcov
  rcases hcov with hcov | ⟨g, hg, hinc⟩
  · exact mem_walkVertices_of_mem_covered hcov
  obtain rfl : g = e := by simpa using hg
  rcases hinc.eq_or_eq_of_isLink hc.isLink with rfl | rfl
  · exact mem_walkVertices_self
  · exact hc.isPath.target_mem_walkVertices
@[simp]
theorem cycleGraph_vertexSet : V(G.cycleGraph u e D) = G.walkVertices u D := by
  rw [cycleGraph, pathGraphOf_vertexSet, hc.walkVertices_round]
theorem cycleGraph_le : G.cycleGraph u e D ≤ G := pathGraphOf_le hc.isWalk_round
theorem cycleGraph_edgeSet : E(G.cycleGraph u e D) = {f | f ∈ D ++ [e]} :=
  pathGraphOf_edgeSet hc.isWalk_round
theorem left_mem_cycleGraph : u ∈ V(G.cycleGraph u e D) := by
  rw [hc.cycleGraph_vertexSet]; exact mem_walkVertices_self
theorem right_mem_cycleGraph : v ∈ V(G.cycleGraph u e D) := by
  rw [hc.cycleGraph_vertexSet]; exact hc.isPath.target_mem_walkVertices
theorem cycleGraph_isLink : (G.cycleGraph u e D).IsLink e u v :=
  pathGraphOf_isLink.2 ⟨by simp, hc.isLink,
    hc.walkVertices_round ▸ mem_walkVertices_self,
    hc.walkVertices_round ▸ hc.isPath.target_mem_walkVertices⟩
theorem cycleGraph_connected : (G.cycleGraph u e D).Connected := by
  refine Connected.of_hub hc.left_mem_cycleGraph fun x hx ↦ ?_
  rw [hc.cycleGraph_vertexSet] at hx
  obtain ⟨W₁, W₂, hcat, h₁, -, -⟩ := hc.isPath.split hx
  refine ⟨W₁, h₁.isWalk.anti hc.cycleGraph_le hc.left_mem_cycleGraph fun g hg ↦ ?_⟩
  rw [hc.cycleGraph_edgeSet]
  exact List.mem_append_left _ (hcat ▸ List.mem_append_left _ hg)
end IsCycleThrough
namespace IsLongCycle
variable (h : G.IsLongCycle e u v D w)
include h
theorem mem_cycleGraph : w ∈ V(G.cycleGraph u e D) := by
  rw [h.isCycle.cycleGraph_vertexSet]; exact h.mem
theorem isTwoConnected : (G.cycleGraph u e D).IsTwoConnected where
  hasThreeVertices :=
    ⟨u, h.isCycle.left_mem_cycleGraph, v, h.isCycle.right_mem_cycleGraph,
      w, h.mem_cycleGraph, h.ne, Ne.symm h.ne_left, Ne.symm h.ne_right⟩
  connected := h.isCycle.cycleGraph_connected
  deleteVerts_connected := by
    intro c _
    set Kc := G.cycleGraph u e D with hKc
    set Pc := G.pathGraphOf u D with hPc
    have hPK : Pc.deleteVerts {c} ≤ Kc.deleteVerts {c} :=
      deleteVerts_mono pathGraphOf_le_cycleGraph _
    have hPpath : Pc.IsPathGraph u D v := h.isPath.isPathGraph_pathGraphOf
    have main : ∀ a b : α, Kc.IsLink e a b → a ≠ c →
        (∀ x ∈ V(Kc), x ≠ c →
          (Pc.deleteVerts {c}).Reaches x a ∨ (Pc.deleteVerts {c}).Reaches x b) →
        (Kc.deleteVerts {c}).Connected := by
      intro a b hab hac hends
      refine Connected.of_hub (mem_deleteVerts_singleton_of_ne hab.left_mem hac) fun x hx ↦ ?_
      rw [vertexSet_deleteVerts] at hx
      obtain ⟨hxK, hxc⟩ := hx
      have hxc' : x ≠ c := by simpa using hxc
      rcases hends x hxK hxc' with hr | hr
      · exact (hr.mono hPK).symm
      ·
        have hbc : b ≠ c := (mem_deleteVerts_singleton.1 (hr.mono hPK).right_mem).2
        have hedge : (Kc.deleteVerts {c}).Reaches b a :=
          ⟨[e], IsWalk.single ((deleteVerts_isLink _ _).2 ⟨hab.symm, by simpa using hbc,
            by simpa using hac⟩)⟩
        exact ((hr.mono hPK).trans hedge).symm
    have hV : ∀ x ∈ V(Kc), x ∈ V(Pc) := fun x hx ↦ by
      rw [hKc, h.isCycle.cycleGraph_vertexSet] at hx; exact hx
    by_cases hcu : u = c
    ·
      refine main v u h.isCycle.cycleGraph_isLink.symm (fun hh ↦ h.ne (hh.trans hcu.symm).symm)
        fun x hx hxc ↦ (hPpath.reaches_an_end (hV x hx) hxc).symm
    · exact main u v h.isCycle.cycleGraph_isLink hcu
        fun x hx hxc ↦ hPpath.reaches_an_end (hV x hx) hxc
end IsLongCycle
example {motive : Graph α β → Prop} [G.Finite] (hG : G.IsTwoConnected)
    (hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x)
    (base : ∀ (e : β) (u v : α) (D : List β) (w : α), G.IsLongCycle e u v D w →
      motive (G.cycleGraph u e D))
    (step : ∀ (B : Graph α β) (a b : α) (D : List β), B.IsTwoConnected → B ≤ G → motive B →
      G.IsPath a D b → a ≠ b → a ∈ V(B) → b ∈ V(B) →
      (∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B)) →
      motive (B.union (G.pathGraphOf a D))) :
    motive G := by
  obtain ⟨e, u, v, D, w, hcyc⟩ := hG.exists_long_cycle hnl
  exact hG.ear_decomposition hnl hcyc.isTwoConnected hcyc.isCycle.cycleGraph_le
    (base e u v D w hcyc)
    fun B a b D' hB _ hBG hmot hpath hab ha hb hint ↦
      step B a b D' hB hBG hmot hpath hab ha hb hint
theorem IsPath.eq_cons_of_inc_left (h : G.IsPath u D v) (hg : g ∈ D) (hinc : G.Inc g u) :
    ∃ w T, D = g :: T ∧ G.IsLink g u w ∧ G.IsPath w T v := by
  cases D with
  | nil => simp at hg
  | cons a T =>
    obtain rfl : g = a := h.eq_head_of_inc_source hg hinc
    cases h with
    | cons hl hT _ => exact ⟨_, T, rfl, hl, hT⟩
theorem IsPath.eq_singleton_of_edge_mem (hBG : B ≤ G) (hpath : G.IsPath u D v) (huv : u ≠ v)
    (hint : ∀ y ∈ G.walkVertices u D, y ≠ u → y ≠ v → y ∉ V(B))
    (hg : g ∈ D) (hgB : g ∈ E(B)) : D = [g] ∧ G.IsLink g u v := by
  have hends : ∀ y, G.Inc g y → y = u ∨ y = v := by
    intro y hy
    by_contra hcon
    push Not at hcon
    exact hint y (mem_walkVertices_of_mem_covered ⟨g, hg, hy⟩) hcon.1 hcon.2
      (mem_vertexSet_of_inc_of_mem_edgeSet hBG hgB hy)
  obtain ⟨p, q, hpq⟩ := exists_isLink_of_mem_edgeSet (hpath.edge_mem hg)
  have hpqne : p ≠ q := by rintro rfl; exact hpath.not_isLoopAt hg p hpq
  have hincu : G.Inc g u := by
    rcases hends p hpq.inc_left with rfl | rfl
    · exact hpq.inc_left
    · rcases hends q hpq.inc_right with rfl | rfl
      · exact hpq.inc_right
      · exact absurd rfl hpqne
  obtain ⟨w, T, rfl, hl, hT⟩ := hpath.eq_cons_of_inc_left hg hincu
  have hwv : w = v := by
    rcases hends w hl.inc_right with rfl | hh
    · exact absurd hl (hpath.not_isLoopAt List.mem_cons_self _)
    · exact hh
  subst hwv
  exact ⟨by rw [hT.eq_nil_of_eq], hl⟩
theorem ear_edges_notMem_or_union_eq (hBG : B ≤ G) (hpath : G.IsPath u D v) (huv : u ≠ v)
    (hu : u ∈ V(B)) (hv : v ∈ V(B))
    (hint : ∀ y ∈ G.walkVertices u D, y ≠ u → y ≠ v → y ∉ V(B)) :
    (∀ g ∈ D, g ∉ E(B)) ∨ B.union (G.pathGraphOf u D) = B := by
  by_cases hall : ∀ g ∈ D, g ∉ E(B)
  · exact Or.inl hall
  refine Or.inr ?_
  push Not at hall
  obtain ⟨g, hg, hgB⟩ := hall
  obtain ⟨rfl, hl⟩ := hpath.eq_singleton_of_edge_mem hBG huv hint hg hgB
  refine le_antisymm (union_le le_rfl ?_) (left_le_union _ _)
  refine ⟨fun y hy ↦ ?_, fun f x y hf ↦ ?_⟩
  · rcases mem_walkVertices_iff.1 (pathGraphOf_vertexSet ▸ hy) with rfl | ⟨f, hf, hinc⟩
    · exact hu
    · obtain rfl : f = g := by simpa using hf
      rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
      exacts [hu, hv]
  · obtain ⟨hfg, hxy, -, -⟩ := pathGraphOf_isLink.1 hf
    obtain rfl : f = g := by simpa using hfg
    exact (hBG.isLink_iff hgB).2 hxy
section Plane
open Schoenflies
variable {β : Type*} {G B P : Graph Plane β} {drawing : β → ℝ → Plane} {z a b : Plane}
  {S : Set Plane} {D : List β}
@[simp]
theorem pointSet_union (B P : Graph Plane β) (drawing : β → ℝ → Plane) :
    pointSet (B.union P) drawing = pointSet B drawing ∪ pointSet P drawing := by
  simp only [pointSet, vertexSet_union, edgeSet_union, Set.biUnion_union]
  ext w
  simp only [Set.mem_union]
  tauto
theorem exterior_union (B P : Graph Plane β) (drawing : β → ℝ → Plane) :
    exterior (B.union P) drawing = exterior B drawing \ pointSet P drawing := by
  rw [exterior, exterior, pointSet_union, Set.compl_union]
  rfl
theorem face_union_subset : face (B.union P) drawing z ⊆ face B drawing z := by
  by_cases hz : z ∈ exterior (B.union P) drawing
  · refine IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn
      (mem_face hz) fun w hw ↦ ?_
    exact ((exterior_union B P drawing) ▸ face_subset_exterior _ _ _ hw).1
  · rw [face, connectedComponentIn_eq_empty hz]
    exact Set.empty_subset _
theorem face_union_eq_of_disjoint (hz : z ∈ exterior B drawing)
    (hdis : Disjoint (face B drawing z) (pointSet P drawing)) :
    face (B.union P) drawing z = face B drawing z := by
  refine Set.Subset.antisymm face_union_subset ?_
  refine IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn
    (mem_face hz) fun w hw ↦ ?_
  rw [exterior_union]
  exact ⟨face_subset_exterior _ _ _ hw, fun hwP ↦ Set.disjoint_left.1 hdis hw hwP⟩
theorem exists_face_of_isPreconnected (hS : IsPreconnected S) (hSne : S.Nonempty)
    (hsub : S ⊆ exterior B drawing) :
    ∃ z ∈ exterior B drawing, S ⊆ face B drawing z := by
  obtain ⟨z, hz⟩ := hSne
  exact ⟨z, hsub hz, hS.subset_connectedComponentIn hz hsub⟩
theorem IsDrawing.edgesCover_inter_pointSet (hG : IsDrawing G drawing) (hBG : B ≤ G)
    (hpath : G.IsPath a D b)
    (hint : ∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B)) :
    edgesCover drawing D ∩ pointSet B drawing ⊆ {a, b} := by
  have key : ∀ p, (∃ f ∈ D, G.Inc f p) → p ∈ V(B) → p = a ∨ p = b := by
    rintro p ⟨f, hf, hinc⟩ hpB
    by_contra hcon
    push Not at hcon
    exact hint p (mem_walkVertices_of_mem_covered ⟨f, hf, hinc⟩) hcon.1 hcon.2 hpB
  rintro p ⟨hpD, hpB⟩
  obtain ⟨f, hf, hpf⟩ := mem_edgesCover_iff.1 hpD
  have hfG : f ∈ E(G) := hpath.edge_mem hf
  rcases hpB with hpV | hpE
  · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hfG
    have hinc : G.Inc f p := by
      rcases hG.vertex_mem_edgeArc hxy (hBG.vertexSet_mono hpV) hpf with rfl | rfl
      exacts [hxy.inc_left, hxy.inc_right]
    exact key p ⟨f, hf, hinc⟩ hpV
  · simp only [Set.mem_iUnion, exists_prop] at hpE
    obtain ⟨g, hgB, hpg⟩ := hpE
    have hfg : f ≠ g := fun hh ↦ hnew f hf (hh ▸ hgB)
    obtain ⟨-, hincf, hincg⟩ := hG.edge_inter hfG (hBG.edgeSet_mono hgB) hfg hpf hpg
    exact key p ⟨f, hf, hincf⟩ (mem_vertexSet_of_inc_of_mem_edgeSet hBG hgB hincg)
theorem IsDrawing.exists_face_of_ear (hG : IsDrawing G drawing) (hBG : B ≤ G)
    (hpath : G.IsPath a D b) (hab : a ≠ b)
    (hint : ∀ y ∈ G.walkVertices a D, y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D, g ∉ E(B)) :
    ∃ z ∈ exterior B drawing, edgesCover drawing D \ {a, b} ⊆ face B drawing z := by
  have harc : IsArcBetween (edgesCover drawing D) a b :=
    hG.path_isArcBetween hpath (hpath.ne_nil hab)
  have hconn := harc.isConnected_diff
  refine exists_face_of_isPreconnected hconn.isPreconnected hconn.nonempty fun w hw hwB ↦ ?_
  exact hw.2 (hG.edgesCover_inter_pointSet hBG hpath hint hnew ⟨hw.1, hwB⟩)
theorem IsDrawing.mono (hG : IsDrawing G drawing) (hBG : B ≤ G) : IsDrawing B drawing where
  edge_param := fun e he ↦ by
    obtain ⟨hc, hi, hl⟩ := hG.edge_param (hBG.edgeSet_mono he)
    exact ⟨hc, hi, (hBG.isLink_iff he).2 hl⟩
  vertex_mem_edgeArc := fun _ _ _ _ hl hv hmem ↦
    hG.vertex_mem_edgeArc (hl.mono hBG) (hBG.vertexSet_mono hv) hmem
  edge_inter := fun e f he hf hef p hpe hpf ↦ by
    obtain ⟨-, hince, hincf⟩ :=
      hG.edge_inter (hBG.edgeSet_mono he) (hBG.edgeSet_mono hf) hef hpe hpf
    obtain ⟨y, hy⟩ := hince
    obtain ⟨y', hy'⟩ := hincf
    exact ⟨mem_vertexSet_of_inc_of_mem_edgeSet hBG he ⟨y, hy⟩,
      ⟨y, (hBG.isLink_iff he).2 hy⟩, ⟨y', (hBG.isLink_iff hf).2 hy'⟩⟩
theorem IsDrawing.ends_mem_frontier_face (hG : IsDrawing G drawing)
    (hopen : IsOpen (face B drawing z)) (hpath : G.IsPath a D b) (hab : a ≠ b)
    (ha : a ∈ V(B)) (hb : b ∈ V(B))
    (hsub : edgesCover drawing D \ {a, b} ⊆ face B drawing z) :
    a ∈ frontier (face B drawing z) ∧ b ∈ frontier (face B drawing z) := by
  have harc : IsArcBetween (edgesCover drawing D) a b :=
    hG.path_isArcBetween hpath (hpath.ne_nil hab)
  have hnot : ∀ y ∈ V(B), y ∉ face B drawing z := fun y hy hyf ↦
    face_subset_exterior _ _ _ hyf (vertexSet_subset_pointSet hy)
  refine ⟨⟨closure_mono hsub harc.left_mem_closure_diff, ?_⟩,
    ⟨closure_mono hsub harc.right_mem_closure_diff, ?_⟩⟩
  · rw [hopen.interior_eq]; exact hnot a ha
  · rw [hopen.interior_eq]; exact hnot b hb
end Plane
end Graph
end


-- === MOD: Schoenflies.FaceCyclesProof ===
section
open Metric Set unitInterval
open scoped Graph
namespace Schoenflies
theorem IsArcBetween.eq_of_subset {A B : Set Plane} {p q : Plane}
    (hA : IsArcBetween A p q) (hB : IsArcBetween B p q) (hBA : B ⊆ A) : B = A := by
  obtain ⟨f, hc, hi, hAim, hf0, hf1⟩ := hA
  refine Set.Subset.antisymm hBA fun x hx => ?_
  by_contra hxB
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ I, f t = x := by rw [← hAim] at hx; exact hx
  have ht0 : (0 : ℝ) < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · exact absurd (hf0 ▸ hB.left_mem) hxB
    · exact h
  have ht1 : t < 1 := by
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · exact absurd (hf1 ▸ hB.right_mem) hxB
    · exact h
  obtain ⟨V₁, hV₁open, hV₁⟩ := image_isRelOpen hc hi (U := Iio t) isOpen_Iio
  obtain ⟨V₂, hV₂open, hV₂⟩ := image_isRelOpen hc hi (U := Ioi t) isOpen_Ioi
  rw [hAim] at hV₁ hV₂
  have hdisj : (A ∩ (V₁ ∩ V₂)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z ⟨hzA, hz₁, hz₂⟩ => ?_
    obtain ⟨s, hs, rfl⟩ : z ∈ f '' (Iio t ∩ I) := by rw [hV₁]; exact ⟨hz₁, hzA⟩
    obtain ⟨r, hr, hrs⟩ : f s ∈ f '' (Ioi t ∩ I) := by rw [hV₂]; exact ⟨hz₂, hzA⟩
    have hrs' : r = s := hi hr.2 hs.2 hrs
    have h1 : t < r := hr.1
    have h2 : s < t := hs.1
    rw [hrs'] at h1
    linarith
  have hsub : B ⊆ V₁ ∪ V₂ := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ I, f s = z := by
      have := hBA hz; rw [← hAim] at this; exact this
    have hst : s ≠ t := by rintro rfl; exact hxB hz
    rcases lt_or_gt_of_ne hst with h | h
    · exact Or.inl (by
        have : f s ∈ V₁ ∩ A := by rw [← hV₁]; exact ⟨s, ⟨h, hs⟩, rfl⟩
        exact this.1)
    · exact Or.inr (by
        have : f s ∈ V₂ ∩ A := by rw [← hV₂]; exact ⟨s, ⟨h, hs⟩, rfl⟩
        exact this.1)
  have hp₁ : (B ∩ V₁).Nonempty := by
    refine ⟨p, hB.left_mem, ?_⟩
    have : f 0 ∈ V₁ ∩ A := by rw [← hV₁]; exact ⟨0, ⟨ht0, zero_mem_I⟩, rfl⟩
    exact hf0 ▸ this.1
  have hq₂ : (B ∩ V₂).Nonempty := by
    refine ⟨q, hB.right_mem, ?_⟩
    have : f 1 ∈ V₂ ∩ A := by rw [← hV₂]; exact ⟨1, ⟨ht1, one_mem_I⟩, rfl⟩
    exact hf1 ▸ this.1
  obtain ⟨z, hzB, hz⟩ :=
    hB.isArc.isConnected.isPreconnected V₁ V₂ hV₁open hV₂open hsub hp₁ hq₂
  rw [Set.eq_empty_iff_forall_notMem] at hdisj
  exact hdisj z ⟨hBA hzB, hz⟩
theorem poly_append_join : ∀ {as : List Plane} (h₁ : as ≠ []) {bs : List Plane} (h₂ : bs ≠ []),
    poly (as ++ bs) = poly as ∪ segment ℝ (as.getLast h₁) (bs.head h₂) ∪ poly bs
  | [], h₁, _, _ => absurd rfl h₁
  | [x], _, bs, h₂ => by
    rw [List.singleton_append, poly_cons_of_ne_nil h₂, poly_singleton,
      List.getLast_singleton]
    rw [Set.union_assoc, Set.singleton_union]
    exact (Set.insert_eq_self.2
      (Set.mem_union_left _ (left_mem_segment ℝ x (bs.head h₂)))).symm
  | x :: y :: as, _, bs, h₂ => by
    have hne : (y :: as) ≠ [] := List.cons_ne_nil _ _
    rw [List.cons_append, poly_cons_of_ne_nil (by simp), poly_cons_cons,
      poly_append_join hne h₂, List.head_append_of_ne_nil hne,
      List.getLast_cons hne]
    ac_rfl
theorem poly_append_of_eq {as bs : List Plane} (h₁ : as ≠ []) (h₂ : bs ≠ [])
    (h : as.getLast h₁ = bs.head h₂) : poly (as ++ bs) = poly as ∪ poly bs := by
  rw [poly_append_join h₁ h₂, h, segment_same, Set.union_assoc, Set.singleton_union,
    Set.insert_eq_self.2 (head_mem_poly h₂)]
theorem connectedComponentIn_diff (S P : Set Plane) (z : Plane) :
    connectedComponentIn (S \ P) z = connectedComponentIn (connectedComponentIn S z \ P) z := by
  by_cases hz : z ∈ S \ P
  · have hcomp : connectedComponentIn (S \ P) z ⊆ connectedComponentIn S z :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz) ((connectedComponentIn_subset _ _).trans Set.sdiff_subset)
    have hzR : z ∈ connectedComponentIn (connectedComponentIn S z \ P) z :=
      mem_connectedComponentIn ⟨mem_connectedComponentIn hz.1, hz.2⟩
    refine Set.Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz) fun w hw =>
          ⟨hcomp hw, (connectedComponentIn_subset _ _ hw).2⟩)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzR fun w hw => ?_)
    have hw' : w ∈ connectedComponentIn S z \ P := connectedComponentIn_subset _ _ hw
    exact ⟨connectedComponentIn_subset _ _ hw'.1, hw'.2⟩
  · rw [connectedComponentIn_eq_empty hz, connectedComponentIn_eq_empty]
    rintro ⟨hw, hwP⟩
    exact hz ⟨connectedComponentIn_subset _ _ hw, hwP⟩
theorem IsArcBetween.exists_poly_eq {A : Set Plane} {p q : Plane} (harc : IsArcBetween A p q)
    (hpoly : IsPolygonal A) (hpq : p ≠ q) :
    ∃ vs : List Plane, ∃ h : vs ≠ [], vs.head h = p ∧ vs.getLast h = q ∧ poly vs = A := by
  obtain ⟨vs, hvs, hhead, hlast, hsub, hsubarc⟩ :=
    exists_simple_poly_of_isPolygonal hpoly harc.isArc.isConnected.isPreconnected hpq
      harc.left_mem harc.right_mem
  exact ⟨vs, hvs, hhead, hlast, harc.eq_of_subset hsubarc hsub⟩
end Schoenflies
namespace Graph
section GeneralWalk
variable {α β : Type*} {G : Graph α β} {u v w x y : α} {e : β} {W W₁ W₂ : List β}
theorem IsPath.append : ∀ {u w v : α} {W₁ W₂ : List β}, G.IsPath u W₁ w → G.IsPath w W₂ v →
    (∀ y ∈ G.walkVertices u W₁, y ∈ G.walkVertices w W₂ → y = w) → G.IsPath u (W₁ ++ W₂) v := by
  intro u w v W₁ W₂ h₁
  induction h₁ with
  | nil hx => intro h₂ _; simpa using h₂
  | @cons u w₀ w e W hl hW hfresh ih =>
    intro h₂ hmeet
    refine List.cons_append .. ▸ IsPath.cons hl
      (ih h₂ fun y hy hy₂ => hmeet y (mem_walkVertices_cons_of_mem hl hy) hy₂) fun hmem => ?_
    rcases mem_walkVertices_iff.1 hmem with rfl | hcov
    · exact hfresh mem_walkVertices_self
    rw [coveredVertices_append] at hcov
    rcases hcov with hcov | hcov
    · exact hfresh (mem_walkVertices_of_mem_covered hcov)
    · have := hmeet u mem_walkVertices_self (mem_walkVertices_of_mem_covered hcov)
      exact hfresh (this ▸ hW.target_mem_walkVertices)
theorem IsPath.split_meet (h : G.IsPath u W v) (hx : x ∈ G.walkVertices u W) :
    ∃ W₁ W₂, W = W₁ ++ W₂ ∧ G.IsPath u W₁ x ∧ G.IsPath x W₂ v ∧
      ∀ y ∈ G.walkVertices u W₁, y ∈ G.walkVertices x W₂ → y = x := by
  induction h with
  | nil hx' =>
    rw [walkVertices_nil] at hx
    obtain rfl := hx
    exact ⟨[], [], rfl, .nil hx', .nil hx', fun y hy _ => by simpa using hy⟩
  | @cons u w v e W hl hW hfresh ih =>
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    · exact ⟨[], e :: W, rfl, .nil hl.left_mem, .cons hl hW hfresh,
        fun y hy _ => by simpa using hy⟩
    obtain ⟨W₁, W₂, rfl, h₁, h₂, hmeet⟩ := ih hx'
    have hsub₁ : W₁ ⊆ W₁ ++ W₂ := List.subset_append_left _ _
    have hsub₂ : W₂ ⊆ W₁ ++ W₂ := List.subset_append_right _ _
    refine ⟨e :: W₁, W₂, rfl, .cons hl h₁ fun hmem => hfresh (walkVertices_mono hsub₁ hmem),
      h₂, fun y hy hy₂ => ?_⟩
    rcases mem_walkVertices_cons hl hy with rfl | hy'
    · exfalso
      rcases mem_walkVertices_iff.1 hy₂ with rfl | hcov
      · exact hfresh (walkVertices_mono hsub₁ h₁.target_mem_walkVertices)
      · exact hfresh (mem_walkVertices_of_mem_covered (coveredVertices_mono hsub₂ hcov))
    · exact hmeet y hy' hy₂
theorem IsWalk.walkVertices_eq_covered (h : G.IsWalk u W v) (hne : W ≠ []) :
    G.walkVertices u W = G.coveredVertices W := by
  refine Set.insert_eq_self.2 ?_
  cases h with
  | nil => exact absurd rfl hne
  | cons hl _ => exact mem_coveredVertices List.mem_cons_self hl.inc_left
theorem IsWalk.walkVertices_reverse_eq (h : G.IsWalk u W v) (hne : W ≠ []) :
    G.walkVertices v W.reverse = G.walkVertices u W := by
  rw [h.reverse.walkVertices_eq_covered (by simpa using hne), coveredVertices_reverse,
    h.walkVertices_eq_covered hne]
theorem IsCycleThrough.split_aux {G : Graph α β} {e : β} {u v c d : α} {D X Y Z : List β}
    (hc : G.IsCycleThrough e u v D) (hD : D = X ++ (Y ++ Z)) (hX : G.IsPath u X c)
    (hY : G.IsPath c Y d) (hZ : G.IsPath d Z v) (hcd : c ≠ d)
    (hM1 : ∀ y ∈ G.walkVertices u X, y ∈ G.walkVertices c (Y ++ Z) → y = c)
    (hM2 : ∀ y ∈ G.walkVertices c Y, y ∈ G.walkVertices d Z → y = d) :
    G.IsPath d (Z ++ e :: X) c ∧ (Y ++ (Z ++ e :: X)).Perm (e :: D) ∧
      ∀ y ∈ G.walkVertices c Y, y ∈ G.walkVertices d (Z ++ e :: X) → y = c ∨ y = d := by
  have hZsub : G.walkVertices d Z ⊆ G.walkVertices c (Y ++ Z) := by
    intro y hy
    rcases mem_walkVertices_iff.1 hy with rfl | hcov
    · exact walkVertices_mono (List.subset_append_left _ _) hY.target_mem_walkVertices
    · exact mem_walkVertices_of_mem_covered (coveredVertices_mono
        (List.subset_append_right _ _) hcov)
  have hclash : ∀ y ∈ G.walkVertices u X, y ∈ G.walkVertices d Z → False := by
    intro y hy hyZ
    obtain rfl : y = c := hM1 y hy (hZsub hyZ)
    exact hcd (hM2 y mem_walkVertices_self hyZ)
  have hvZ : v ∈ G.walkVertices d Z := hZ.target_mem_walkVertices
  have hvX : v ∉ G.walkVertices u X := fun hh => hclash v hh hvZ
  have hePath : G.IsPath v (e :: X) c := IsPath.cons hc.isLink.symm hX hvX
  have hcons : ∀ y ∈ G.walkVertices v (e :: X), y = v ∨ y ∈ G.walkVertices u X := by
    intro y hy
    rcases mem_walkVertices_iff.1 hy with rfl | ⟨g, hg, hinc⟩
    · exact Or.inl rfl
    rcases List.mem_cons.1 hg with rfl | hg'
    · rcases hinc.eq_or_eq_of_isLink hc.isLink with rfl | rfl
      · exact Or.inr mem_walkVertices_self
      · exact Or.inl rfl
    · exact Or.inr (mem_walkVertices_of_mem_covered ⟨g, hg', hinc⟩)
  refine ⟨hZ.append hePath fun y hy hy' => ?_, ?_, fun y hy hy' => ?_⟩
  · rcases hcons y hy' with rfl | hyX
    · rfl
    · exact absurd hyX fun hh => hclash y hh hy
  · subst hD
    rw [show Y ++ (Z ++ e :: X) = (Y ++ Z) ++ (e :: X) by rw [List.append_assoc]]
    exact List.perm_middle.trans (List.Perm.cons _ List.perm_append_comm)
  ·
    rcases mem_walkVertices_iff.1 hy' with rfl | hcov
    · exact Or.inr rfl
    rw [coveredVertices_append] at hcov
    rcases hcov with hcovZ | hcovE
    · exact Or.inr (hM2 y hy (mem_walkVertices_of_mem_covered hcovZ))
    · rcases hcons y (mem_walkVertices_of_mem_covered hcovE) with rfl | hyX
      · exact Or.inr (hM2 y hy hvZ)
      · exact Or.inl (hM1 y hyX (walkVertices_mono (List.subset_append_left _ _) hy))
theorem IsCycleThrough.split_at {G : Graph α β} {e : β} {u v a b : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) (ha : a ∈ G.walkVertices u D) (hb : b ∈ G.walkVertices u D)
    (hab : a ≠ b) :
    ∃ D₁ D₂ : List β, G.IsPath a D₁ b ∧ G.IsPath b D₂ a ∧ (D₁ ++ D₂).Perm (e :: D) ∧
      ∀ y ∈ G.walkVertices a D₁, y ∈ G.walkVertices b D₂ → y = a ∨ y = b := by
  obtain ⟨P, Q, hPQ, hP, hQ, hM1⟩ := hc.isPath.split_meet ha
  have hcases : b ∈ G.walkVertices a Q ∨ b ∈ G.walkVertices u P := by
    rw [hPQ] at hb
    rcases mem_walkVertices_iff.1 hb with rfl | hcov
    · exact Or.inr mem_walkVertices_self
    rw [coveredVertices_append] at hcov
    rcases hcov with h | h
    · exact Or.inr (mem_walkVertices_of_mem_covered h)
    · exact Or.inl (mem_walkVertices_of_mem_covered h)
  rcases hcases with hbQ | hbP
  ·
    obtain ⟨Q₁, Q₂, hQ12, hQ1, hQ2, hM2⟩ := hQ.split_meet hbQ
    obtain ⟨hpath, hperm, hmeet⟩ := hc.split_aux (X := P) (Y := Q₁) (Z := Q₂)
      (by rw [hPQ, hQ12]) hP hQ1 hQ2 hab (by rw [← hQ12]; exact hM1) hM2
    exact ⟨Q₁, Q₂ ++ e :: P, hQ1, hpath, hperm, hmeet⟩
  ·
    obtain ⟨P₁, P₂, hP12, hP1, hP2, hM2⟩ := hP.split_meet hbP
    have hP1sub : G.walkVertices u P₁ ⊆ G.walkVertices u P :=
      walkVertices_mono (by rw [hP12]; exact List.subset_append_left _ _)
    have hP2sub : G.walkVertices b P₂ ⊆ G.walkVertices u P := by
      intro y hy
      rcases mem_walkVertices_iff.1 hy with rfl | hcov
      · exact hbP
      · exact mem_walkVertices_of_mem_covered
          (coveredVertices_mono (by rw [hP12]; exact List.subset_append_right _ _) hcov)
    have hM1' : ∀ y ∈ G.walkVertices u P₁, y ∈ G.walkVertices b (P₂ ++ Q) → y = b := by
      intro y hy hy'
      rcases mem_walkVertices_iff.1 hy' with rfl | hcov
      · rfl
      rw [coveredVertices_append] at hcov
      rcases hcov with h | h
      · exact hM2 y hy (mem_walkVertices_of_mem_covered h)
      ·
        exfalso
        obtain rfl : y = a := hM1 y (hP1sub hy) (mem_walkVertices_of_mem_covered h)
        exact hab (hM2 y hy hP2.target_mem_walkVertices)
    obtain ⟨hpath, hperm, hmeet⟩ := hc.split_aux (X := P₁) (Y := P₂) (Z := Q)
      (by rw [hPQ, hP12, List.append_assoc]) hP1 hP2 hQ (Ne.symm hab) hM1'
      fun y hy hy' => hM1 y (hP2sub hy) hy'
    refine ⟨Q ++ e :: P₁, P₂, hpath, hP2, List.perm_append_comm.trans hperm, fun y hy hy' => ?_⟩
    exact (hmeet y hy' hy).symm
theorem coveredVertices_congr_of_le {H G : Graph α β} (hHG : H ≤ G) (hW : ∀ f ∈ W, f ∈ E(H)) :
    G.coveredVertices W = H.coveredVertices W := by
  ext x
  constructor
  · rintro ⟨g, hg, y, hy⟩
    exact ⟨g, hg, y, (hHG.isLink_iff (hW g hg)).2 hy⟩
  · rintro ⟨g, hg, y, hy⟩
    exact ⟨g, hg, y, hy.mono hHG⟩
theorem walkVertices_congr_of_le {H G : Graph α β} (hHG : H ≤ G) (hW : ∀ f ∈ W, f ∈ E(H)) :
    G.walkVertices u W = H.walkVertices u W := by
  rw [walkVertices, walkVertices, coveredVertices_congr_of_le hHG hW]
theorem exists_spliced_cycle {B G : Graph α β} (hBG : B ≤ G) {a b : α} {D₁ D' : List β}
    (hD1 : B.IsPath a D₁ b) (hear : G.IsPath a D' b) (hab : a ≠ b)
    (hnew : ∀ g ∈ D', g ∉ E(B))
    (hint : ∀ y ∈ G.walkVertices a D', y ≠ a → y ≠ b → y ∉ V(B)) :
    ∃ (f : β) (x y : α) (T : List β),
      (B.union (G.pathGraphOf a D')).IsCycleThrough f x y T ∧ (f :: T).Perm (D₁ ++ D') := by
  obtain ⟨f, T, rfl⟩ : ∃ f T, D' = f :: T := by
    cases D' with
    | nil => exact absurd hear.isWalk.eq_of_nil hab
    | cons f T => exact ⟨f, T, rfl⟩
  obtain ⟨w, hl, hT, hfresh⟩ :
      ∃ w, G.IsLink f a w ∧ G.IsPath w T b ∧ a ∉ G.walkVertices w T := by
    cases hear with
    | cons hl hT hfr => exact ⟨_, hl, hT, hfr⟩
  set P := G.pathGraphOf a (f :: T) with hP
  have hPG : P ≤ G := pathGraphOf_le hear.isWalk
  have hcompat : B.Compatible P := Compatible.of_le_le hBG hPG
  have hPB : P ≤ B.union P := hcompat.right_le_union
  have hBB : B ≤ B.union P := left_le_union _ _
  have hedges : ∀ g ∈ T, g ∈ E(P) := fun g hg => by
    rw [pathGraphOf_edgeSet hear.isWalk]; exact List.mem_cons_of_mem _ hg
  have hTrev : (B.union P).IsPath b T.reverse w := by
    refine ((hT.reverse.anti hPG ?_ ?_).mono hPB)
    · rw [pathGraphOf_vertexSet]; exact hear.isWalk.target_mem_walkVertices
    · intro g hg; exact hedges g (List.mem_reverse.1 hg)
  have hD1' : (B.union P).IsPath a D₁ b := hD1.mono hBB
  have hTedges : ∀ g ∈ T.reverse, g ∈ E(P) := fun g hg => hedges g (List.mem_reverse.1 hg)
  have hcovP : ∀ W' : List β, (∀ g ∈ W', g ∈ E(P)) →
      (B.union P).coveredVertices W' = G.coveredVertices W' := by
    intro W' hW'
    rw [coveredVertices_congr_of_le hPB hW', ← coveredVertices_congr_of_le hPG hW']
  have hmeet : ∀ y ∈ (B.union P).walkVertices a D₁, y ∈ (B.union P).walkVertices b T.reverse →
      y = b := by
    intro y hy hy'
    have hyB : y ∈ V(B) := by
      rw [walkVertices_congr_of_le hBB (fun g hg => hD1.edge_mem hg)] at hy
      exact hD1.isWalk.walkVertices_subset hy
    have hy'' : y = b ∨ y ∈ G.coveredVertices T := by
      rcases mem_walkVertices_iff.1 hy' with rfl | hcov
      · exact Or.inl rfl
      · rw [hcovP _ hTedges, coveredVertices_reverse] at hcov
        exact Or.inr hcov
    rcases hy'' with rfl | hcov
    · rfl
    have hyD : y ∈ G.walkVertices a (f :: T) :=
      mem_walkVertices_of_mem_covered (coveredVertices_mono (List.subset_cons_self _ _) hcov)
    by_contra hyb
    obtain rfl : y = a := by
      by_contra hya
      exact hint y hyD hya hyb hyB
    exact hfresh (mem_walkVertices_of_mem_covered hcov)
  refine ⟨f, a, w, D₁ ++ T.reverse, ⟨?_, hD1'.append hTrev hmeet, ?_⟩, ?_⟩
  · exact (pathGraphOf_isLink.2 ⟨List.mem_cons_self, hl, mem_walkVertices_self,
      mem_walkVertices_of_mem_covered ⟨f, List.mem_cons_self, hl.inc_right⟩⟩).mono hPB
  ·
    intro hmem
    rcases List.mem_append.1 hmem with h | h
    · exact hnew f List.mem_cons_self (hD1.edge_mem h)
    · exact (List.nodup_cons.1 hear.nodup).1 (List.mem_reverse.1 h)
  · exact ((List.reverse_perm T).append_left D₁).cons f |>.trans List.perm_middle.symm
end GeneralWalk
open Schoenflies
variable {β : Type*} {G B : Graph Plane β} {drawing : β → ℝ → Plane}
variable {e f : β} {u v w z a b : Plane} {W D : List β}
theorem IsDrawing.exists_poly_eq_edgesCover (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e)) (hW : G.IsWalk u W v) (hne : W ≠ []) :
    ∃ vs : List Plane, ∃ hv : vs ≠ [], vs.head hv = u ∧ vs.getLast hv = v ∧
      poly vs = edgesCover drawing W := by
  induction hW with
  | nil => exact absurd rfl hne
  | @cons u w v e W hl hW ih =>
    have hedge : ∃ vs : List Plane, ∃ hv : vs ≠ [], vs.head hv = u ∧ vs.getLast hv = w ∧
        poly vs = edgeArc drawing e :=
      (h.edge_isArcBetween hl).exists_poly_eq (hpoly e hl.edge_mem) (h.ne_of_isLink hl)
    obtain ⟨es, hes, heshead, heslast, hespoly⟩ := hedge
    rcases eq_or_ne W [] with rfl | hWne
    · obtain rfl : w = v := hW.eq_of_nil
      exact ⟨es, hes, heshead, heslast, by
        rw [hespoly, edgesCover_cons, edgesCover_nil, Set.union_empty]⟩
    · obtain ⟨vs, hvs, hhead, hlast, hpolyv⟩ := ih hWne
      refine ⟨es ++ vs, by simp [hes], ?_, ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hes]; exact heshead
      · rw [List.getLast_append_of_ne_nil _ hvs]; exact hlast
      · rw [poly_append_of_eq hes hvs (by rw [heslast, hhead]), hespoly, hpolyv,
          edgesCover_cons]
theorem IsCycleThrough.isWalk_cons {α : Type*} {G : Graph α β} {e : β} {u v : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) : G.IsWalk v (e :: D) v :=
  IsWalk.cons hc.isLink.symm hc.isPath.isWalk
theorem IsDrawing.cycle_isSeparating (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e)) {e : β} {u v : Plane} {D : List β}
    (hc : G.IsCycleThrough e u v D) : IsSeparating (edgesCover drawing (e :: D)) := by
  obtain ⟨m, P, hP⟩ := exists_closedPolygon (h.cycle_isJordanCurve hc)
    (h.isPolygonal_edgesCover hpoly hc.isWalk_cons (List.cons_ne_nil _ _))
  exact hP ▸ P.isSeparating_carrier
theorem IsDrawing.inc_mem_edgeArc (h : IsDrawing G drawing) {x : Plane} (hinc : G.Inc e x) :
    x ∈ edgeArc drawing e := by
  obtain ⟨y, hy⟩ := hinc
  exact (h.edge_isArcBetween hy).left_mem
theorem IsDrawing.pointSet_pathGraphOf (h : IsDrawing G drawing) (hW : G.IsWalk u W v)
    (hne : W ≠ []) : pointSet (G.pathGraphOf u W) drawing = edgesCover drawing W := by
  obtain ⟨f, T, rfl⟩ : ∃ f T, W = f :: T := by
    cases W with
    | nil => exact absurd rfl hne
    | cons f T => exact ⟨f, T, rfl⟩
  refine Set.Subset.antisymm (Set.union_subset ?_ ?_) ?_
  ·
    intro x hx
    rw [pathGraphOf_vertexSet] at hx
    rcases mem_walkVertices_iff.1 hx with rfl | ⟨g, hg, hinc⟩
    · cases hW with
      | cons hl _ => exact mem_edgesCover List.mem_cons_self (h.inc_mem_edgeArc hl.inc_left)
    · exact mem_edgesCover hg (h.inc_mem_edgeArc hinc)
  · refine Set.iUnion₂_subset fun g hg => ?_
    rw [pathGraphOf_edgeSet hW] at hg
    exact fun z hz => mem_edgesCover hg hz
  · intro z hz
    obtain ⟨g, hg, hzg⟩ := mem_edgesCover_iff.1 hz
    refine edgeArc_subset_pointSet ?_ hzg
    rw [pathGraphOf_edgeSet hW]
    exact hg
theorem IsDrawing.pointSet_cycleGraph (h : IsDrawing G drawing) {e : β} {u v : Plane}
    {D : List β} (hc : G.IsCycleThrough e u v D) :
    pointSet (G.cycleGraph u e D) drawing = edgesCover drawing (e :: D) := by
  have hround := h.pointSet_pathGraphOf hc.isWalk_round (by simp)
  rw [cycleGraph, hround]
  refine Set.Subset.antisymm (edgesCover_mono fun g hg => ?_) (edgesCover_mono fun g hg => ?_)
  · rcases List.mem_append.1 hg with hg' | hg'
    · exact List.mem_cons_of_mem _ hg'
    · obtain rfl : g = e := by simpa using hg'
      exact List.mem_cons_self
  · rcases List.mem_cons.1 hg with rfl | hg'
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ hg'
public structure IsFaceCycle (G : Graph Plane β) (drawing : β → ℝ → Plane) (z : Plane)
    (e : β) (u v : Plane) (D : List β) : Prop where
  isCycle : G.IsCycleThrough e u v D
  isSeparating : IsSeparating (edgesCover drawing (e :: D))
  isRegionOf : IsRegionOf (edgesCover drawing (e :: D)) (face G drawing z)
namespace IsFaceCycle
variable {e : β} {u v : Plane} {D : List β}
theorem frontier_eq (h : IsFaceCycle G drawing z e u v D) :
    frontier (face G drawing z) = edgesCover drawing (e :: D) :=
  h.isRegionOf.frontier_eq h.isSeparating
theorem eq_inside_or_outside (h : IsFaceCycle G drawing z e u v D) :
    face G drawing z = inside (edgesCover drawing (e :: D)) ∨
      face G drawing z = outside (edgesCover drawing (e :: D)) := h.isRegionOf
theorem eq_inside_of_isBounded (h : IsFaceCycle G drawing z e u v D)
    (hbdd : Bornology.IsBounded (face G drawing z)) :
    face G drawing z = inside (edgesCover drawing (e :: D)) := by
  rcases h.isRegionOf with hin | hout
  · exact hin
  · exact absurd (hout ▸ hbdd) h.isSeparating.not_isBounded_outside
theorem mono (h : IsFaceCycle B drawing z e u v D) (hBG : B ≤ G)
    (hface : face G drawing z = face B drawing z) : IsFaceCycle G drawing z e u v D where
  isCycle := ⟨h.isCycle.isLink.mono hBG, h.isCycle.isPath.mono hBG, h.isCycle.notMem⟩
  isSeparating := h.isSeparating
  isRegionOf := hface ▸ h.isRegionOf
end IsFaceCycle
public def HasFaceCycles (G : Graph Plane β) (drawing : β → ℝ → Plane) : Prop :=
  ∀ z ∈ exterior G drawing, ∃ (e : β) (u v : Plane) (D : List β), IsFaceCycle G drawing z e u v D
theorem IsDrawing.hasFaceCycles_cycleGraph (h : IsDrawing G drawing)
    (hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc drawing e)) {e : β} {u v : Plane} {D : List β}
    (hc : G.IsCycleThrough e u v D) : HasFaceCycles (G.cycleGraph u e D) drawing := by
  have hsep : IsSeparating (edgesCover drawing (e :: D)) := h.cycle_isSeparating hpoly hc
  have hcyc : (G.cycleGraph u e D).IsCycleThrough e u v D :=
    ⟨hc.cycleGraph_isLink,
      hc.isPath.anti hc.cycleGraph_le hc.left_mem_cycleGraph fun g hg => by
        rw [hc.cycleGraph_edgeSet]; exact List.mem_append_left _ hg,
      hc.notMem⟩
  intro z hz
  refine ⟨e, u, v, D, hcyc, hsep, ?_⟩
  rw [face, exterior, h.pointSet_cycleGraph hc]
  refine hsep.isRegionOf_connectedComponentIn ?_
  rw [exterior, h.pointSet_cycleGraph hc] at hz
  exact hz
theorem IsDrawing.mem_walkVertices_of_mem_edgesCover (h : IsDrawing G drawing) {e : β}
    {u v z : Plane} {D : List β} (hc : G.IsCycleThrough e u v D) (hzV : z ∈ V(G))
    (hz : z ∈ edgesCover drawing (e :: D)) : z ∈ G.walkVertices u D := by
  obtain ⟨g, hg, hzg⟩ := mem_edgesCover_iff.1 hz
  rcases List.mem_cons.1 hg with rfl | hg'
  · rcases h.vertex_mem_edgeArc hc.isLink hzV hzg with rfl | rfl
    · exact mem_walkVertices_self
    · exact hc.isPath.target_mem_walkVertices
  · obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet (hc.isPath.edge_mem hg')
    rcases h.vertex_mem_edgeArc hxy hzV hzg with rfl | rfl
    · exact mem_walkVertices_of_mem_covered ⟨g, hg', hxy.inc_left⟩
    · exact mem_walkVertices_of_mem_covered ⟨g, hg', hxy.inc_right⟩
theorem IsDrawing.arcs_of_split (h : IsDrawing G drawing) {a b : Plane} {D₁ D₂ : List β}
    (h₁ : G.IsPath a D₁ b) (h₂ : G.IsPath b D₂ a) (hab : a ≠ b)
    (hdisj : ∀ g ∈ D₁, g ∉ D₂)
    (hmeet : ∀ y ∈ G.walkVertices a D₁, y ∈ G.walkVertices b D₂ → y = a ∨ y = b) :
    IsArcBetween (edgesCover drawing D₁) a b ∧ IsArcBetween (edgesCover drawing D₂) b a ∧
      edgesCover drawing D₁ ∩ edgesCover drawing D₂ = {a, b} := by
  have harc₁ : IsArcBetween (edgesCover drawing D₁) a b :=
    h.path_isArcBetween h₁ (h₁.ne_nil hab)
  have harc₂ : IsArcBetween (edgesCover drawing D₂) b a :=
    h.path_isArcBetween h₂ (h₂.ne_nil (Ne.symm hab))
  refine ⟨harc₁, harc₂, Set.Subset.antisymm (fun z ⟨hz₁, hz₂⟩ => ?_) ?_⟩
  ·
    obtain ⟨g₁, hg₁, hzg₁⟩ := mem_edgesCover_iff.1 hz₁
    obtain ⟨g₂, hg₂, hzg₂⟩ := mem_edgesCover_iff.1 hz₂
    have hne : g₁ ≠ g₂ := fun hh => hdisj g₁ hg₁ (hh ▸ hg₂)
    obtain ⟨-, hinc₁, hinc₂⟩ :=
      h.edge_inter (h₁.edge_mem hg₁) (h₂.edge_mem hg₂) hne hzg₁ hzg₂
    exact hmeet z (mem_walkVertices_of_mem_covered ⟨g₁, hg₁, hinc₁⟩)
      (mem_walkVertices_of_mem_covered ⟨g₂, hg₂, hinc₂⟩)
  · rintro z (rfl | rfl)
    exacts [⟨harc₁.left_mem, harc₂.right_mem⟩, ⟨harc₁.right_mem, harc₂.left_mem⟩]
end Graph
namespace Schoenflies
public def CrosscutSplitsRegion : Prop :=
  ∀ (J A₁ A₂ P Ω : Set Plane) (p q : Plane),
    IsSeparating J → IsPolygonal J → IsPolygonal P →
    IsArcBetween A₁ p q → IsArcBetween A₂ p q → A₁ ∪ A₂ = J → A₁ ∩ A₂ = {p, q} →
    IsArcBetween P p q → P ∩ J = {p, q} → IsRegionOf J Ω → P \ {p, q} ⊆ Ω →
    ∀ z ∈ Ω \ P, IsRegionOf (A₁ ∪ P) (connectedComponentIn (Ω \ P) z) ∨
      IsRegionOf (A₂ ∪ P) (connectedComponentIn (Ω \ P) z)
end Schoenflies
namespace Graph
open Schoenflies
variable {β : Type*} {G B : Graph Plane β} {drawing : β → ℝ → Plane}
variable {e f : β} {u v w z a b : Plane} {W D : List β}
theorem edgesCover_append (drawing : β → ℝ → Plane) (W₁ W₂ : List β) :
    edgesCover drawing (W₁ ++ W₂) = edgesCover drawing W₁ ∪ edgesCover drawing W₂ := by
  refine Set.Subset.antisymm (fun z hz => ?_)
    (Set.union_subset (edgesCover_mono (List.subset_append_left _ _))
      (edgesCover_mono (List.subset_append_right _ _)))
  obtain ⟨g, hg, hzg⟩ := mem_edgesCover_iff.1 hz
  exact (List.mem_append.1 hg).imp (fun h => mem_edgesCover h hzg) fun h => mem_edgesCover h hzg
theorem edgesCover_perm {W₁ W₂ : List β} (hp : W₁.Perm W₂) :
    edgesCover drawing W₁ = edgesCover drawing W₂ :=
  Set.Subset.antisymm (edgesCover_mono fun _ hg => hp.mem_iff.1 hg)
    (edgesCover_mono fun _ hg => hp.mem_iff.2 hg)
theorem edgesCover_reverse (drawing : β → ℝ → Plane) (W : List β) :
    edgesCover drawing W.reverse = edgesCover drawing W := edgesCover_perm (List.reverse_perm W)
theorem IsDrawing.hasFaceCycles_union [G.Finite] (h : IsDrawing G drawing)
    (hobl : CrosscutSplitsRegion) (hpoly : ∀ g ∈ E(G), IsPolygonal (edgeArc drawing g))
    (hBG : B ≤ G) (hmot : HasFaceCycles B drawing) {D' : List β}
    (hpath : G.IsPath a D' b) (hab : a ≠ b) (ha : a ∈ V(B)) (hb : b ∈ V(B))
    (hint : ∀ y ∈ G.walkVertices a D', y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D', g ∉ E(B)) :
    HasFaceCycles (B.union (G.pathGraphOf a D')) drawing := by
  haveI : B.Finite := Finite.of_le hBG
  have hB : IsDrawing B drawing := h.mono hBG
  have hne : D' ≠ [] := hpath.ne_nil hab
  have hPG : G.pathGraphOf a D' ≤ G := pathGraphOf_le hpath.isWalk
  have hB'G : B.union (G.pathGraphOf a D') ≤ G := union_le hBG hPG
  have hBB' : B ≤ B.union (G.pathGraphOf a D') := left_le_union _ _
  have hB' : IsDrawing (B.union (G.pathGraphOf a D')) drawing := h.mono hB'G
  have hpoly' : ∀ g ∈ E(B.union (G.pathGraphOf a D')), IsPolygonal (edgeArc drawing g) :=
    fun g hg => hpoly g (hB'G.edgeSet_mono hg)
  have hQarc : IsArcBetween (edgesCover drawing D') a b := h.path_isArcBetween hpath hne
  have hQpoly : IsPolygonal (edgesCover drawing D') :=
    h.isPolygonal_edgesCover hpoly hpath.isWalk hne
  have hext : exterior (B.union (G.pathGraphOf a D')) drawing =
      exterior B drawing \ edgesCover drawing D' := by
    rw [exterior_union, h.pointSet_pathGraphOf hpath.isWalk hne]
  obtain ⟨z₀, hz₀, hsub₀⟩ := h.exists_face_of_ear hBG hpath hab hint hnew
  have hQinter : ∀ w ∈ edgesCover drawing D', w ∈ exterior B drawing →
      w ∈ face B drawing z₀ := by
    intro w hw hwe
    refine hsub₀ ⟨hw, fun hcon => hwe ?_⟩
    rcases hcon with rfl | rfl
    exacts [vertexSet_subset_pointSet ha, vertexSet_subset_pointSet hb]
  intro z hz
  rw [hext] at hz
  obtain ⟨hzB, hzQ⟩ := hz
  obtain ⟨e, u, v, D, hface⟩ := hmot z hzB
  by_cases hsame : face B drawing z = face B drawing z₀
  ·
    have hopenF : IsOpen (face B drawing z₀) := hB.isOpen_face z₀
    obtain ⟨haF, hbF⟩ := h.ends_mem_frontier_face hopenF hpath hab ha hb hsub₀
    have hfr : frontier (face B drawing z₀) = edgesCover drawing (e :: D) := by
      rw [← hsame]; exact hface.frontier_eq
    have haW : a ∈ B.walkVertices u D :=
      hB.mem_walkVertices_of_mem_edgesCover hface.isCycle ha (hfr ▸ haF)
    have hbW : b ∈ B.walkVertices u D :=
      hB.mem_walkVertices_of_mem_edgesCover hface.isCycle hb (hfr ▸ hbF)
    obtain ⟨D₁, D₂, hD1, hD2, hperm, hmeet⟩ := hface.isCycle.split_at haW hbW hab
    have hnodup : (e :: D).Nodup := List.nodup_cons.2 ⟨hface.isCycle.notMem,
      hface.isCycle.isPath.nodup⟩
    have hdisj : ∀ g ∈ D₁, g ∉ D₂ := fun g hg hg₂ =>
      (List.nodup_append.1 (hperm.nodup_iff.2 hnodup)).2.2 g hg g hg₂ rfl
    obtain ⟨harc₁, harc₂, hinter⟩ := hB.arcs_of_split hD1 hD2 hab hdisj hmeet
    have hunion : edgesCover drawing D₁ ∪ edgesCover drawing D₂ = edgesCover drawing (e :: D) := by
      rw [← edgesCover_append, edgesCover_perm hperm]
    have hJsub : edgesCover drawing (e :: D) ⊆ pointSet B drawing :=
      edgesCover_subset_pointSet fun g hg => by
        rcases List.mem_cons.1 hg with rfl | hg'
        exacts [hface.isCycle.isLink.edge_mem, hface.isCycle.isPath.edge_mem hg']
    have hmeetJ : edgesCover drawing D' ∩ edgesCover drawing (e :: D) = {a, b} := by
      refine Set.Subset.antisymm (fun w hw =>
        h.edgesCover_inter_pointSet hBG hpath hint hnew ⟨hw.1, hJsub hw.2⟩) ?_
      rintro w (rfl | rfl)
      exacts [⟨hQarc.left_mem, hfr ▸ haF⟩, ⟨hQarc.right_mem, hfr ▸ hbF⟩]
    have hzF : z ∈ face B drawing z \ edgesCover drawing D' := ⟨mem_face hzB, hzQ⟩
    have hfaceEq : face (B.union (G.pathGraphOf a D')) drawing z =
        connectedComponentIn (face B drawing z \ edgesCover drawing D') z := by
      have hstep : face (B.union (G.pathGraphOf a D')) drawing z =
          connectedComponentIn (exterior B drawing \ edgesCover drawing D') z := by
        rw [face, hext]
      rw [hstep, connectedComponentIn_diff]
      rfl
    have hcross := hobl (edgesCover drawing (e :: D)) (edgesCover drawing D₁)
      (edgesCover drawing D₂) (edgesCover drawing D') (face B drawing z) a b
      hface.isSeparating
      (h.isPolygonal_edgesCover hpoly (hface.isCycle.isWalk_cons.mono hBG)
        (List.cons_ne_nil _ _))
      hQpoly harc₁ harc₂.reverse hunion hinter hQarc hmeetJ hface.isRegionOf
      (by rw [hsame]; exact hsub₀) z hzF
    rcases hcross with hreg | hreg
    · obtain ⟨f, x, y, T, hcyc, hpermT⟩ := exists_spliced_cycle hBG hD1 hpath hab hnew hint
      have hcov : edgesCover drawing (f :: T) =
          edgesCover drawing D₁ ∪ edgesCover drawing D' := by
        rw [edgesCover_perm hpermT, edgesCover_append]
      exact ⟨f, x, y, T, hcyc, hB'.cycle_isSeparating hpoly' hcyc,
        by rw [hcov, hfaceEq]; exact hreg⟩
    · obtain ⟨f, x, y, T, hcyc, hpermT⟩ :=
        exists_spliced_cycle hBG hD2.reverse hpath hab hnew hint
      have hcov : edgesCover drawing (f :: T) =
          edgesCover drawing D₂ ∪ edgesCover drawing D' := by
        rw [edgesCover_perm hpermT, edgesCover_append, edgesCover_reverse]
      exact ⟨f, x, y, T, hcyc, hB'.cycle_isSeparating hpoly' hcyc,
        by rw [hcov, hfaceEq]; exact hreg⟩
  ·
    have hdis : Disjoint (face B drawing z) (pointSet (G.pathGraphOf a D') drawing) := by
      rw [h.pointSet_pathGraphOf hpath.isWalk hne, Set.disjoint_left]
      intro w hw hwQ
      refine absurd ?_ hsame
      refine (face_eq_or_disjoint (G := B) (drawing := drawing) z z₀).resolve_right fun hd => ?_
      exact Set.disjoint_left.1 hd hw (hQinter w hwQ (face_subset_exterior _ _ _ hw))
    exact ⟨e, u, v, D, hface.mono hBB' (face_union_eq_of_disjoint hzB hdis)⟩
theorem face_cycles [G.Finite] (hobl : CrosscutSplitsRegion) (h : IsDrawing G drawing)
    (hpoly : ∀ g ∈ E(G), IsPolygonal (edgeArc drawing g)) (hG : G.IsTwoConnected) :
    HasFaceCycles G drawing := by
  have hnl : ∀ ⦃g x⦄, ¬ G.IsLoopAt g x := fun g x => h.not_isLoopAt g x
  obtain ⟨e, u, v, D, w, hcyc⟩ := hG.exists_long_cycle hnl
  refine hG.ear_decomposition (motive := fun B => HasFaceCycles B drawing) hnl
    hcyc.isTwoConnected hcyc.isCycle.cycleGraph_le
    (h.hasFaceCycles_cycleGraph hpoly hcyc.isCycle) ?_
  intro B a b D' _ _ hBG hmot hpathD hab haB hbB hintB
  rcases ear_edges_notMem_or_union_eq hBG hpathD hab haB hbB hintB with hnew | heq
  · exact h.hasFaceCycles_union hobl hpoly hBG hmot hpathD hab haB hbB hintB hnew
  · rw [heq]; exact hmot
end Graph
end

-- === MOD: Schoenflies.FaceCyclesLand ===
section
open Bornology Metric Set
namespace Schoenflies
theorem isSeparating_of_isJordanCurve {S : Set Plane} (hJ : IsJordanCurve S)
    (hP : IsPolygonal S) : IsSeparating S := by
  obtain ⟨m, Q, hQ⟩ := exists_closedPolygon hJ hP
  exact hQ ▸ Q.isSeparating_carrier
theorem IsArcBetween.ne {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) : p ≠ q := by
  obtain ⟨f, -, hinj, -, hf0, hf1⟩ := h
  intro he
  have h01 : (0 : ℝ) = 1 := hinj zero_mem_I one_mem_I (by rw [hf0, hf1, he])
  norm_num at h01
theorem isChainFrom_segsOf : ∀ (vs : List Plane) (h : vs ≠ []),
    IsChainFrom (segsOf vs) (vs.head h) (vs.getLast h)
  | [], h => absurd rfl h
  | [v], _ => by simpa using isChainFrom_nil v
  | u :: v :: rest, hu => by
    classical
    have hne : (v :: rest) ≠ [] := List.cons_ne_nil _ _
    have ih : IsChainFrom (segsOf (v :: rest)) v ((v :: rest).getLast hne) :=
      isChainFrom_segsOf (v :: rest) hne
    have hgl : (u :: v :: rest).getLast hu = (v :: rest).getLast hne := List.getLast_cons hne
    rw [show (u :: v :: rest).head hu = u from rfl, hgl, segsOf_cons_cons]
    split_ifs with huv
    · rw [huv]; exact ih
    · intro f
      simp only [List.map_cons, List.sum_cons]
      rw [ih f]
      linear_combination add_self_zmod_two (f v)
theorem two_arcs_unique_of_isClosed {C A₁ A₂ D₁ D₂ : Set Plane} {p q : Plane}
    (hA : A₁ ∪ A₂ = C) (hAi : A₁ ∩ A₂ = {p, q})
    (hD : D₁ ∪ D₂ = C) (hDi : D₁ ∩ D₂ = {p, q})
    (hA1 : IsArcBetween A₁ p q) (hA2 : IsArcBetween A₂ p q)
    (hc1 : IsClosed D₁) (hc2 : IsClosed D₂)
    (hn1 : ¬ D₁ ⊆ ({p, q} : Set Plane)) (hn2 : ¬ D₂ ⊆ ({p, q} : Set Plane)) :
    (A₁ = D₁ ∧ A₂ = D₂) ∨ (A₁ = D₂ ∧ A₂ = D₁) := by
  have hpA : p ∈ A₁ ∩ A₂ := by rw [hAi]; exact Or.inl rfl
  have hqA : q ∈ A₁ ∩ A₂ := by rw [hAi]; exact Or.inr rfl
  have hpD : p ∈ D₁ ∩ D₂ := by rw [hDi]; exact Or.inl rfl
  have hqD : q ∈ D₁ ∩ D₂ := by rw [hDi]; exact Or.inr rfl
  have key : ∀ A : Set Plane, IsArcBetween A p q → A ⊆ C → A ⊆ D₁ ∨ A ⊆ D₂ := by
    intro A hAar hAC
    obtain ⟨hconn, hne⟩ := hAar.preconnected_diff
    have hsub : A \ {p, q} ⊆ D₁ᶜ ∪ D₂ᶜ := by
      intro w hw
      by_cases h1 : w ∈ D₁
      · by_cases h2 : w ∈ D₂
        · exact absurd (show w ∈ ({p, q} : Set Plane) by rw [← hDi]; exact ⟨h1, h2⟩) hw.2
        · exact Or.inr h2
      · exact Or.inl h1
    have hnone : ¬ ((A \ {p, q}) ∩ (D₁ᶜ ∩ D₂ᶜ)).Nonempty := by
      rintro ⟨w, hw, h1, h2⟩
      have hwC : w ∈ C := hAC hw.1
      rw [← hD] at hwC
      exact hwC.elim h1 h2
    have hends : ∀ D : Set Plane, p ∈ D → q ∈ D → A \ {p, q} ⊆ D → A ⊆ D := by
      intro D hpD' hqD' hsub' w hw
      by_cases hwpq : w ∈ ({p, q} : Set Plane)
      · rcases hwpq with rfl | rfl
        exacts [hpD', hqD']
      · exact hsub' ⟨hw, hwpq⟩
    by_cases hcase : ((A \ {p, q}) ∩ D₁ᶜ).Nonempty
    · refine Or.inr (hends D₂ hpD.2 hqD.2 fun w hw => ?_)
      by_contra hwD2
      exact hnone (hconn _ _ hc1.isOpen_compl hc2.isOpen_compl hsub hcase ⟨w, hw, hwD2⟩)
    · refine Or.inl (hends D₁ hpD.1 hqD.1 fun w hw => ?_)
      by_contra hwD1
      exact hcase ⟨w, hw, hwD1⟩
  have hnotboth : ∀ D D' : Set Plane, D ∪ D' = C → D ∩ D' = {p, q} →
      ¬ D' ⊆ ({p, q} : Set Plane) → A₁ ⊆ D → A₂ ⊆ D → False := by
    intro D D' hDD hDDi hD'n h1 h2
    refine hD'n ?_
    rw [← hDDi]
    intro w hw
    have hwC : w ∈ C := by rw [← hDD]; exact Or.inr hw
    rw [← hA] at hwC
    exact hwC.elim (fun h => ⟨h1 h, hw⟩) fun h => ⟨h2 h, hw⟩
  have heq : ∀ X Y X' Y' : Set Plane, X ∪ Y = C → X' ∪ Y' = C → X' ∩ Y' = {p, q} →
      p ∈ X → q ∈ X → X ⊆ X' → Y ⊆ Y' → X = X' := by
    intro X Y X' Y' hXY hX'Y' hX'Y'i hpX hqX hXX hYY
    refine Set.Subset.antisymm hXX fun w hw => ?_
    have hwC : w ∈ C := by rw [← hX'Y']; exact Or.inl hw
    rw [← hXY] at hwC
    rcases hwC with h | h
    · exact h
    · have hwpq : w ∈ ({p, q} : Set Plane) := by rw [← hX'Y'i]; exact ⟨hw, hYY h⟩
      rcases hwpq with rfl | rfl
      exacts [hpX, hqX]
  have hAC₁ : A₁ ⊆ C := by rw [← hA]; exact Set.subset_union_left
  have hAC₂ : A₂ ⊆ C := by rw [← hA]; exact Set.subset_union_right
  rcases key A₁ hA1 hAC₁ with h1 | h1 <;> rcases key A₂ hA2 hAC₂ with h2 | h2
  · exact absurd (hnotboth D₁ D₂ hD hDi hn2 h1 h2) (by simp)
  · exact Or.inl ⟨heq A₁ A₂ D₁ D₂ hA hD hDi hpA.1 hqA.1 h1 h2,
      heq A₂ A₁ D₂ D₁ (by rw [Set.union_comm]; exact hA) (by rw [Set.union_comm]; exact hD)
        (by rw [Set.inter_comm]; exact hDi) hpA.2 hqA.2 h2 h1⟩
  · exact Or.inr ⟨heq A₁ A₂ D₂ D₁ hA (by rw [Set.union_comm]; exact hD)
      (by rw [Set.inter_comm]; exact hDi) hpA.1 hqA.1 h1 h2,
      heq A₂ A₁ D₁ D₂ (by rw [Set.union_comm]; exact hA) hD hDi hpA.2 hqA.2 h2 h1⟩
  · exact absurd (hnotboth D₂ D₁ (by rw [Set.union_comm]; exact hD)
      (by rw [Set.inter_comm]; exact hDi) hn1 h1 h2) (by simp)
theorem crosscutSplitsRegion : CrosscutSplitsRegion := by
  intro J A₁ A₂ P Ω p q hJsep hJpoly hPpoly hA1 hA2 hunion hinter hParc hPJ hΩ hPsub z hz
  have hpq : p ≠ q := hA1.ne
  have hpJ : p ∈ J := by rw [← hunion]; exact Or.inl hA1.left_mem
  have hqJ : q ∈ J := by rw [← hunion]; exact Or.inl hA1.right_mem
  obtain ⟨m, C, a, k, hcar, hva, hvb, hk1, hk2⟩ :=
    exists_prePolygon_split hJsep.isJordanCurve hJpoly hpJ hqJ hpq
  have hk3 : k ≤ m + 3 := by omega
  have hDunion : C.arc a k ∪ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = J := by
    rw [C.arc_union a hk3, hcar]
  have hDinter : C.arc a k ∩ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = {p, q} := by
    rw [C.arc_inter a hk1 hk2, hva, hvb]
  have hD1n : ¬ C.arc a k ⊆ ({p, q} : Set Plane) := by
    rw [← hva, ← hvb]; exact C.arc_not_subset_endpoints a hk1 hk2
  have hD2n : ¬ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ⊆ ({p, q} : Set Plane) := by
    have h := C.arc_not_subset_endpoints (a + (k : ZMod (m + 3))) (k := m + 3 - k)
      (by omega) (by omega)
    rw [zmod_add_sub_cancel hk3 a, hva, hvb, Set.pair_comm q p] at h
    exact h
  have hids := two_arcs_unique_of_isClosed hunion hinter hDunion hDinter hA1 hA2
    (C.isCompact_arc a k).isClosed (C.isCompact_arc _ _).isClosed hD1n hD2n
  have harc1 : IsArcBetween (C.arc a k) p q := by
    rcases hids with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact e1 ▸ hA1
    · exact e2 ▸ hA2
  have harc2 : IsArcBetween (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k)) p q := by
    rcases hids with ⟨-, e2⟩ | ⟨e1, -⟩
    · exact e2 ▸ hA2
    · exact e1 ▸ hA1
  have hD1J : C.arc a k ⊆ J := by rw [← hcar]; exact C.arc_subset_carrier a k
  have hD2J : C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ⊆ J := by
    rw [← hcar]; exact C.arc_subset_carrier _ _
  have hpqD1 : ({p, q} : Set Plane) ⊆ C.arc a k := by
    rw [← hDinter]; exact Set.inter_subset_left
  have hpqD2 : ({p, q} : Set Plane) ⊆ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) := by
    rw [← hDinter]; exact Set.inter_subset_right
  obtain ⟨ws, hwsne, hwhead, hwlast, hwpoly⟩ := hParc.exists_poly_eq hPpoly hpq
  obtain ⟨ws', hwsne', hwhead', hwlast', hwpoly'⟩ := hParc.reverse.exists_poly_eq hPpoly hpq.symm
  have hKcover : cover (segsOf ws) = P := by
    rw [cover_segsOf_eq (a := p) (b := q) (by rw [hwpoly]; exact hParc.left_mem)
      (by rw [hwpoly]; exact hParc.right_mem) hpq, hwpoly]
  have hKchain : IsChainFrom (segsOf ws) p q := by
    have h := isChainFrom_segsOf ws hwsne
    rwa [hwhead, hwlast] at h
  have hpolyD1P : IsPolygonal (C.arc a k ∪ P) :=
    ⟨C.arcList a k ++ ws', by
      rw [poly_append_of_eq (C.arcList_ne_nil a k) hwsne'
          (by rw [PrePolygon.getLast_arcList k C a, hvb, hwhead']),
        PrePolygon.poly_arcList_of_pos C a hk1, hwpoly']⟩
  have hpolyD2P : IsPolygonal (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) :=
    ⟨C.arcList (a + (k : ZMod (m + 3))) (m + 3 - k) ++ ws, by
      rw [poly_append_of_eq (C.arcList_ne_nil _ _) hwsne
          (by rw [PrePolygon.getLast_arcList (m + 3 - k) C _, zmod_add_sub_cancel hk3 a, hva,
            hwhead]),
        PrePolygon.poly_arcList_of_pos C _ (by omega : 1 ≤ m + 3 - k), hwpoly]⟩
  have hmeetP : ∀ (S : Set Plane), S ⊆ J → ∀ w ∈ S, w ∈ P → w = p ∨ w = q := by
    intro S hSJ w hw hwP
    have hmem : w ∈ ({p, q} : Set Plane) := by rw [← hPJ]; exact ⟨hwP, hSJ hw⟩
    simpa using hmem
  have hJ1 : IsSeparating (C.arc a k ∪ P) :=
    isSeparating_of_isJordanCurve (isJordanCurve_union harc1 hParc (hmeetP _ hD1J)) hpolyD1P
  have hJ2 : IsSeparating (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) :=
    isSeparating_of_isJordanCurve (isJordanCurve_union harc2 hParc (hmeetP _ hD2J)) hpolyD2P
  obtain ⟨Ω', hΩpair⟩ : ∃ Ω' : Set Plane, IsRegionPair J Ω Ω' := by
    rcases hΩ with h | h
    · exact ⟨outside J, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨inside J, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨y, hy⟩ := (hΩpair.right.isConnected hJsep).nonempty
  have hyJ : y ∉ J := hΩpair.right.subset_compl hy
  have hnotP : ∀ w ∈ Ω', w ∉ P := by
    intro w hw hwP
    have hwJ : w ∉ J := hΩpair.right.subset_compl hw
    have hwpq : w ∉ ({p, q} : Set Plane) := by
      rintro (rfl | rfl)
      exacts [hwJ hpJ, hwJ hqJ]
    exact Set.disjoint_left.1 hΩpair.disjoint (hPsub ⟨hwP, hwpq⟩) hw
  have hΩ'sub : ∀ S : Set Plane, S ⊆ J → Ω' ⊆ (S ∪ P)ᶜ := by
    intro S hSJ w hw
    rintro (h | h)
    · exact hΩpair.right.subset_compl hw (hSJ h)
    · exact hnotP w hw h
  have hyJ1 : y ∉ C.arc a k ∪ P := hΩ'sub _ hD1J hy
  have hyJ2 : y ∉ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P := hΩ'sub _ hD2J hy
  have hΩW1 : Ω' ⊆ connectedComponentIn (C.arc a k ∪ P)ᶜ y :=
    (hΩpair.right.isConnected hJsep).isPreconnected.subset_connectedComponentIn hy
      (hΩ'sub _ hD1J)
  have hΩW2 : Ω' ⊆
      connectedComponentIn (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P)ᶜ y :=
    (hΩpair.right.isConnected hJsep).isPreconnected.subset_connectedComponentIn hy
      (hΩ'sub _ hD2J)
  have heqΩ' : connectedComponentIn Jᶜ y = Ω' := hΩpair.right.connectedComponentIn_eq hJsep hy
  obtain ⟨⟨-, hV1comp⟩, ⟨-, hV2comp⟩, -, -, -⟩ :=
    crosscut_cells hJsep hJ1 hJ2 hD1J hD2J (by rw [hPJ]; exact hpqD1) (by rw [hPJ]; exact hpqD2)
      (arcs_ne (le_of_eq hDinter) hD1n) hΩpair (hJ1.isRegionPair_farRegion hyJ1) hΩW1
      (hJ2.isRegionPair_farRegion hyJ2) hΩW2
  obtain ⟨u, hu, hlev⟩ := exists_direction_hgt_ne (C.pieces ++ segsOf ws) (by
    intro Q hQ
    rcases List.mem_append.1 hQ with h | h
    · exact C.pieces_nondeg Q h
    · exact segsOf_nondeg ws Q h)
  have hlevC : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2 :=
    fun Q hQ => hlev Q (List.mem_append_left _ hQ)
  have hlevK : ∀ Q ∈ segsOf ws, hgt u Q.1 ≠ hgt u Q.2 :=
    fun Q hQ => hlev Q (List.mem_append_right _ hQ)
  have hlev1 : ∀ Q ∈ C.arcPieces a k ++ segsOf ws, hgt u Q.1 ≠ hgt u Q.2 :=
    hgt_ne_append (PrePolygon.arcPieces_hgt_ne hlevC) hlevK
  have hlev2 : ∀ Q ∈ C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws,
      hgt u Q.1 ≠ hgt u Q.2 := hgt_ne_append (PrePolygon.arcPieces_hgt_ne hlevC) hlevK
  have hchain1 : IsChainFrom (C.arcPieces a k) p q := by
    have h := C.isChainFrom_arcPieces a k
    rwa [hva, hvb] at h
  have hchain2 : IsChainFrom (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k)) q p := by
    have h := C.isChainFrom_arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k)
    rw [zmod_add_sub_cancel hk3 a] at h
    rwa [hva, hvb] at h
  have hclosed1 : IsClosedChain (C.arcPieces a k ++ segsOf ws) :=
    hchain1.isClosedChain_append hKchain
  have hclosed2 : IsClosedChain
      (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) :=
    isChainFrom_self_iff.1 (hchain2.append hKchain)
  have hcov1 : cover (C.arcPieces a k ++ segsOf ws) = C.arc a k ∪ P := by
    rw [cover_append, hKcover]
    rfl
  have hcov2 : cover (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws)
      = C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P := by
    rw [cover_append, hKcover]
    rfl
  have hsplit : ∀ w : Plane,
      parity u (C.arcPieces a k ++ segsOf ws) w
        + parity u (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) w
        = parity u C.pieces w :=
    fun w => parity_split u (C.sameEdges_arcPieces_split a hk3) (List.Perm.refl _)
      (List.Perm.refl _) w
  have hexh : ∀ w ∈ Ω \ P, w ∈ farRegion (C.arc a k ∪ P) y ∨
      w ∈ farRegion (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) y := by
    intro w hw
    by_contra hcon
    push Not at hcon
    obtain ⟨hn1, hn2⟩ := hcon
    have hwJ : w ∉ J := hΩ.subset_compl hw.1
    have hw1 : w ∉ C.arc a k ∪ P := by
      rintro (h | h)
      · exact hwJ (hD1J h)
      · exact hw.2 h
    have hw2 : w ∉ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P := by
      rintro (h | h)
      · exact hwJ (hD2J h)
      · exact hw.2 h
    have hmem1 : w ∈ connectedComponentIn (C.arc a k ∪ P)ᶜ y := by
      by_contra hc1
      exact hn1 ⟨hw1, hc1⟩
    have hmem2 : w ∈
        connectedComponentIn (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P)ᶜ y := by
      by_contra hc2
      exact hn2 ⟨hw2, hc2⟩
    have hp1 : parity u (C.arcPieces a k ++ segsOf ws) w
        = parity u (C.arcPieces a k ++ segsOf ws) y :=
      parity_eq_of_mem_connectedComponentIn hu hlev1 hclosed1 (by rw [hcov1]; exact hyJ1)
        (by rw [hcov1]; exact hmem1)
    have hp2 : parity u (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) w
        = parity u (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) y :=
      parity_eq_of_mem_connectedComponentIn hu hlev2 hclosed2 (by rw [hcov2]; exact hyJ2)
        (by rw [hcov2]; exact hmem2)
    have hkey : parity u C.pieces w = parity u C.pieces y := by
      rw [← hsplit w, ← hsplit y, hp1, hp2]
    rcases hΩpair with ⟨hin, hout⟩ | ⟨hout, hin⟩
    · rw [C.parity_eq_one_of_mem_inside hu hlevC
          (show w ∈ inside C.carrier by rw [hcar]; exact hin ▸ hw.1),
        C.parity_eq_zero_of_mem_outside hu hlevC
          (show y ∈ outside C.carrier by rw [hcar]; exact hout ▸ hy)] at hkey
      exact absurd hkey (by decide)
    · rw [C.parity_eq_zero_of_mem_outside hu hlevC
          (show w ∈ outside C.carrier by rw [hcar]; exact hout ▸ hw.1),
        C.parity_eq_one_of_mem_inside hu hlevC
          (show y ∈ inside C.carrier by rw [hcar]; exact hin ▸ hy)] at hkey
      exact absurd hkey (by decide)
  rcases hids with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases hexh z hz with hv | hv
    · exact Or.inl (by rw [e1, hV1comp z hv]; exact hJ1.isRegionOf_farRegion hyJ1)
    · exact Or.inr (by rw [e2, hV2comp z hv]; exact hJ2.isRegionOf_farRegion hyJ2)
  · rcases hexh z hz with hv | hv
    · exact Or.inr (by rw [e2, hV1comp z hv]; exact hJ1.isRegionOf_farRegion hyJ1)
    · exact Or.inl (by rw [e1, hV2comp z hv]; exact hJ2.isRegionOf_farRegion hyJ2)
end Schoenflies
namespace Graph
open scoped Graph
open Schoenflies
variable {β : Type*} {G B : Graph Plane β} {drawing : β → ℝ → Plane} {a b : Plane}
theorem IsDrawing.hasFaceCycles_union' [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ g ∈ E(G), IsPolygonal (edgeArc drawing g))
    (hBG : B ≤ G) (hmot : HasFaceCycles B drawing) {D' : List β}
    (hpath : G.IsPath a D' b) (hab : a ≠ b) (ha : a ∈ V(B)) (hb : b ∈ V(B))
    (hint : ∀ y ∈ G.walkVertices a D', y ≠ a → y ≠ b → y ∉ V(B))
    (hnew : ∀ g ∈ D', g ∉ E(B)) :
    HasFaceCycles (B.union (G.pathGraphOf a D')) drawing :=
  h.hasFaceCycles_union crosscutSplitsRegion hpoly hBG hmot hpath hab ha hb hint hnew
theorem face_cycles' [G.Finite] (h : IsDrawing G drawing)
    (hpoly : ∀ g ∈ E(G), IsPolygonal (edgeArc drawing g)) (hG : G.IsTwoConnected) :
    HasFaceCycles G drawing :=
  face_cycles crosscutSplitsRegion h hpoly hG
theorem IsFaceCycle.eq_inside_of_isBounded' {z : Plane} {e : β} {u v : Plane} {D : List β}
    (hf : IsFaceCycle G drawing z e u v D)
    (hbdd : Bornology.IsBounded (face G drawing z)) :
    face G drawing z = Schoenflies.inside (edgesCover drawing (e :: D)) :=
  hf.eq_inside_of_isBounded hbdd
end Graph
end


-- === MOD: Schoenflies.OuterChain ===
section
open Set Schoenflies
open scoped Graph
namespace Graph
section General
variable {α β : Type*} {Γ : ℕ → Graph α β} {G K : Graph α β} {i m p : ℕ}
public def chainUnion (Γ : ℕ → Graph α β) (i : ℕ) : ℕ → Graph α β
  | 0 => Γ i
  | m + 1 => (chainUnion Γ i m).union (Γ (i + m + 1))
@[simp]
theorem chainUnion_zero (Γ : ℕ → Graph α β) (i : ℕ) : chainUnion Γ i 0 = Γ i := rfl
@[simp]
theorem chainUnion_succ (Γ : ℕ → Graph α β) (i m : ℕ) :
    chainUnion Γ i (m + 1) = (chainUnion Γ i m).union (Γ (i + m + 1)) := rfl
theorem chainUnion_one (Γ : ℕ → Graph α β) (i : ℕ) :
    chainUnion Γ i 1 = (Γ i).union (Γ (i + 1)) := rfl
theorem mem_vertexSet_chainUnion {x : α} :
    x ∈ V(chainUnion Γ i m) ↔ ∃ p, i ≤ p ∧ p ≤ i + m ∧ x ∈ V(Γ p) := by
  induction m with
  | zero =>
    refine ⟨fun h => ⟨i, le_rfl, by omega, h⟩, ?_⟩
    rintro ⟨p, hp, hp', hx⟩
    obtain rfl : p = i := by omega
    exact hx
  | succ m ih =>
    rw [chainUnion_succ, vertexSet_union, Set.mem_union, ih]
    constructor
    · rintro (⟨p, hp, hp', hx⟩ | hx)
      · exact ⟨p, hp, by omega, hx⟩
      · exact ⟨i + m + 1, by omega, by omega, hx⟩
    · rintro ⟨p, hp, hp', hx⟩
      rcases Nat.lt_or_ge p (i + m + 1) with h | h
      · exact Or.inl ⟨p, hp, by omega, hx⟩
      · obtain rfl : p = i + m + 1 := by omega
        exact Or.inr hx
theorem mem_edgeSet_chainUnion {e : β} :
    e ∈ E(chainUnion Γ i m) ↔ ∃ p, i ≤ p ∧ p ≤ i + m ∧ e ∈ E(Γ p) := by
  induction m with
  | zero =>
    refine ⟨fun h => ⟨i, le_rfl, by omega, h⟩, ?_⟩
    rintro ⟨p, hp, hp', he⟩
    obtain rfl : p = i := by omega
    exact he
  | succ m ih =>
    rw [chainUnion_succ, edgeSet_union, Set.mem_union, ih]
    constructor
    · rintro (⟨p, hp, hp', he⟩ | he)
      · exact ⟨p, hp, by omega, he⟩
      · exact ⟨i + m + 1, by omega, by omega, he⟩
    · rintro ⟨p, hp, hp', he⟩
      rcases Nat.lt_or_ge p (i + m + 1) with h | h
      · exact Or.inl ⟨p, hp, by omega, he⟩
      · obtain rfl : p = i + m + 1 := by omega
        exact Or.inr he
theorem chainUnion_le (h : ∀ p, i ≤ p → p ≤ i + m → Γ p ≤ G) : chainUnion Γ i m ≤ G := by
  induction m with
  | zero => exact h i le_rfl le_rfl
  | succ m ih =>
    exact union_le (ih fun p hp hp' => h p hp (by omega)) (h (i + m + 1) (by omega) le_rfl)
theorem le_chainUnion (hle : ∀ q, i ≤ q → q ≤ i + m → Γ q ≤ G) (hp : i ≤ p) (hp' : p ≤ i + m) :
    Γ p ≤ chainUnion Γ i m := by
  induction m with
  | zero =>
    obtain rfl : p = i := by omega
    exact le_rfl
  | succ m ih =>
    rcases Nat.lt_or_ge p (i + m + 1) with h | h
    · exact (ih (fun q hq hq' => hle q hq (by omega)) (by omega)).trans (left_le_union _ _)
    · obtain rfl : p = i + m + 1 := by omega
      have hcompat : (chainUnion Γ i m).Compatible (Γ (i + m + 1)) :=
        Compatible.of_le_le (chainUnion_le fun q hq hq' => hle q hq (by omega))
          (hle _ (by omega) le_rfl)
      exact hcompat.right_le_union
theorem chainUnion_finite (h : ∀ p, i ≤ p → p ≤ i + m → (Γ p).Finite) :
    (chainUnion Γ i m).Finite := by
  induction m with
  | zero => exact h i le_rfl le_rfl
  | succ m ih =>
    have h1 := ih fun p hp hp' => h p hp (by omega)
    have h2 := h (i + m + 1) (by omega) le_rfl
    exact { finite_vertexSet := by
              rw [chainUnion_succ, vertexSet_union]
              exact h1.finite_vertexSet.union h2.finite_vertexSet
            finite_edgeSet := by
              rw [chainUnion_succ, edgeSet_union]
              exact h1.finite_edgeSet.union h2.finite_edgeSet }
theorem chainUnion_isTwoConnected (hle : ∀ q, i ≤ q → q ≤ i + m → Γ q ≤ G)
    (htc : ∀ q, i ≤ q → q ≤ i + m → (Γ q).IsTwoConnected)
    (hmeet : ∀ q, i ≤ q → q < i + m → ∃ a b : α, a ≠ b ∧ a ∈ V(Γ q) ∧ a ∈ V(Γ (q + 1)) ∧
      b ∈ V(Γ q) ∧ b ∈ V(Γ (q + 1))) :
    (chainUnion Γ i m).IsTwoConnected := by
  induction m with
  | zero => exact htc i le_rfl le_rfl
  | succ m ih =>
    have hle' : ∀ q, i ≤ q → q ≤ i + m → Γ q ≤ G := fun q hq hq' => hle q hq (by omega)
    have hih := ih hle' (fun q hq hq' => htc q hq (by omega))
      (fun q hq hq' => hmeet q hq (by omega))
    obtain ⟨a, b, hab, haq, haq', hbq, hbq'⟩ := hmeet (i + m) (by omega) (by omega)
    have hsub : Γ (i + m) ≤ chainUnion Γ i m := le_chainUnion hle' (by omega) le_rfl
    have hcompat : (chainUnion Γ i m).Compatible (Γ (i + m + 1)) :=
      Compatible.of_le_le (chainUnion_le hle') (hle _ (by omega) le_rfl)
    exact hih.union hcompat (htc _ (by omega) le_rfl) hab (hsub.vertexSet_mono haq) haq'
      (hsub.vertexSet_mono hbq) hbq'
theorem IsCycleThrough.mem_edgeSet_cons {e g : β} {u v : α} {D : List β}
    (h : G.IsCycleThrough e u v D) (hg : g ∈ e :: D) : g ∈ E(G) := by
  rcases List.mem_cons.1 hg with rfl | hg
  · exact h.isLink.edge_mem
  · exact h.isPath.edge_mem hg
theorem IsCycleThrough.anti {e : β} {u v : α} {D : List β} (h : G.IsCycleThrough e u v D)
    (hKG : K ≤ G) (hE : ∀ g ∈ e :: D, g ∈ E(K)) : K.IsCycleThrough e u v D := by
  have he : e ∈ E(K) := hE e List.mem_cons_self
  have hl : K.IsLink e u v := (hKG.isLink_iff he).2 h.isLink
  exact ⟨hl, h.isPath.anti hKG hl.left_mem fun g hg => hE g (List.mem_cons_of_mem _ hg),
    h.notMem⟩
theorem IsCycleThrough.mono {e : β} {u v : α} {D : List β} (h : K.IsCycleThrough e u v D)
    (hKG : K ≤ G) : G.IsCycleThrough e u v D :=
  ⟨h.isLink.mono hKG, h.isPath.mono hKG, h.notMem⟩
public structure IsCycleCrosscut (H F : Graph α β) (e : β) (u v : α) (D : List β) (a b : α)
    (R D₁ D₂ : List β) : Prop where
  ne : a ≠ b
  arc₁ : H.IsPath a D₁ b
  arc₂ : H.IsPath b D₂ a
  split : (D₁ ++ D₂).Perm (e :: D)
  isPath : H.IsPath a R b
  mem_left : a ∈ H.walkVertices u D
  mem_right : b ∈ H.walkVertices u D
  edges_mem : ∀ g ∈ R, g ∈ E(F)
  edges_new : ∀ g ∈ R, g ∉ D ++ [e]
  interior : ∀ y ∈ H.walkVertices a R, y ≠ a → y ≠ b → y ∉ H.walkVertices u D
  outside₁ : ∃ g ∈ D₁, g ∉ E(F)
  outside₂ : ∃ g ∈ D₂, g ∉ E(F)
theorem exists_spliced_cycles {H F : Graph α β} {e : β} {u v a b : α} {D R D₁ D₂ : List β}
    (hcyc : H.IsCycleThrough e u v D) (hcc : IsCycleCrosscut H F e u v D a b R D₁ D₂) :
    ∃ (e₁ e₂ : β) (u₁ v₁ u₂ v₂ : α) (T₁ T₂ : List β),
      H.IsCycleThrough e₁ u₁ v₁ T₁ ∧ H.IsCycleThrough e₂ u₂ v₂ T₂ ∧
        (e₁ :: T₁).Perm (D₁ ++ R) ∧ (e₂ :: T₂).Perm (D₂ ++ R) := by
  have hBle : H.cycleGraph u e D ≤ H := hcyc.cycleGraph_le
  have haB : a ∈ V(H.cycleGraph u e D) := by
    rw [hcyc.cycleGraph_vertexSet]; exact hcc.mem_left
  have harc : ∀ {W : List β}, (∀ g ∈ W, g ∈ D₁ ++ D₂) →
      ∀ g ∈ W, g ∈ E(H.cycleGraph u e D) := by
    intro W hW g hg
    rw [hcyc.cycleGraph_edgeSet, Set.mem_setOf_eq, List.mem_append]
    rcases List.mem_cons.1 (hcc.split.mem_iff.1 (hW g hg)) with rfl | h
    · exact Or.inr (List.mem_singleton_self _)
    · exact Or.inl h
  have hnew : ∀ g ∈ R, g ∉ E(H.cycleGraph u e D) := by
    intro g hg hmem
    rw [hcyc.cycleGraph_edgeSet, Set.mem_setOf_eq] at hmem
    exact hcc.edges_new g hg hmem
  have hint : ∀ y ∈ H.walkVertices a R, y ≠ a → y ≠ b → y ∉ V(H.cycleGraph u e D) := by
    intro y hy hya hyb
    rw [hcyc.cycleGraph_vertexSet]
    exact hcc.interior y hy hya hyb
  have hHle : (H.cycleGraph u e D).union (H.pathGraphOf a R) ≤ H :=
    union_le hBle (pathGraphOf_le hcc.isPath.isWalk)
  obtain ⟨f₁, x₁, y₁, T₁, hc₁, hp₁⟩ :=
    exists_spliced_cycle hBle
      (hcc.arc₁.anti hBle haB (harc fun g hg => List.mem_append_left _ hg))
      hcc.isPath hcc.ne hnew hint
  obtain ⟨f₂, x₂, y₂, T₂, hc₂, hp₂⟩ :=
    exists_spliced_cycle hBle
      (hcc.arc₂.reverse.anti hBle haB
        (harc fun g hg => List.mem_append_right _ (List.mem_reverse.1 hg)))
      hcc.isPath hcc.ne hnew hint
  exact ⟨f₁, f₂, x₁, y₁, x₂, y₂, T₁, T₂, hc₁.mono hHle, hc₂.mono hHle, hp₁,
    hp₂.trans ((List.reverse_perm D₂).append_right R)⟩
public def edgesOutside (H : Graph α β) (W : List β) : Set β := {g | g ∈ W ∧ g ∉ E(H)}
theorem mem_edgesOutside {H : Graph α β} {W : List β} {g : β} :
    g ∈ edgesOutside H W ↔ g ∈ W ∧ g ∉ E(H) := Iff.rfl
theorem finite_edgesOutside (H : Graph α β) (W : List β) : (edgesOutside H W).Finite :=
  (W.finite_toSet).subset fun _ hg => hg.1
theorem edgesOutside_append (H : Graph α β) (W₁ W₂ : List β) :
    edgesOutside H (W₁ ++ W₂) = edgesOutside H W₁ ∪ edgesOutside H W₂ := by
  ext g
  simp only [mem_edgesOutside, List.mem_append, Set.mem_union]
  tauto
theorem edgesOutside_perm {H : Graph α β} {W₁ W₂ : List β} (hp : W₁.Perm W₂) :
    edgesOutside H W₁ = edgesOutside H W₂ := by
  ext g
  simp only [mem_edgesOutside, hp.mem_iff]
theorem edgesOutside_eq_empty {H : Graph α β} {W : List β} (h : ∀ g ∈ W, g ∈ E(H)) :
    edgesOutside H W = ∅ := by
  ext g
  simp only [mem_edgesOutside, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact h g
theorem edgesOutside_splice_lt {H : Graph α β} {W W' D₁ D₂ R : List β} (hnodup : W.Nodup)
    (hperm : W.Perm (D₁ ++ D₂)) (hperm' : W'.Perm (D₁ ++ R)) (hR : ∀ g ∈ R, g ∈ E(H))
    (hD₂ : ∃ g ∈ D₂, g ∉ E(H)) :
    (edgesOutside H W').ncard < (edgesOutside H W).ncard := by
  obtain ⟨g, hgD₂, hgH⟩ := hD₂
  have hdisj : List.Disjoint D₁ D₂ :=
    List.disjoint_of_nodup_append ((List.Perm.nodup_iff hperm).1 hnodup)
  have hW' : edgesOutside H W' = edgesOutside H D₁ := by
    rw [edgesOutside_perm hperm', edgesOutside_append, edgesOutside_eq_empty hR,
      Set.union_empty]
  have hW : edgesOutside H W = edgesOutside H D₁ ∪ edgesOutside H D₂ := by
    rw [edgesOutside_perm hperm, edgesOutside_append]
  have hsub : edgesOutside H W' ⊆ edgesOutside H W := by
    rw [hW', hW]; exact Set.subset_union_left
  refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).2 ⟨g, ?_, ?_⟩)
    (finite_edgesOutside H W)
  · rw [hW]; exact Or.inr ⟨hgD₂, hgH⟩
  · rw [hW']
    exact fun hg' => hdisj hg'.1 hgD₂
end General
section Plane
variable {β : Type*} {H K : Graph Plane β} {drawing : β → ℝ → Plane} {x : Plane}
public def Encloses (H : Graph Plane β) (drawing : β → ℝ → Plane) (x : Plane) : Prop :=
  ∃ (e : β) (u v : Plane) (D : List β),
    H.IsCycleThrough e u v D ∧ x ∈ inside (edgesCover drawing (e :: D))
theorem Encloses.mono (hHK : H ≤ K) (h : Encloses H drawing x) : Encloses K drawing x := by
  obtain ⟨e, u, v, D, hc, hin⟩ := h
  exact ⟨e, u, v, D, ⟨hc.isLink.mono hHK, hc.isPath.mono hHK, hc.notMem⟩, hin⟩
theorem isBounded_face_of_encloses (hx : x ∈ exterior H drawing)
    (henc : Encloses H drawing x) : Bornology.IsBounded (face H drawing x) := by
  obtain ⟨e, u, v, D, hcyc, hin⟩ := henc
  have hsub : edgesCover drawing (e :: D) ⊆ pointSet H drawing :=
    edgesCover_subset_pointSet fun g hg => hcyc.mem_edgeSet_cons hg
  have h1 : face H drawing x ⊆ connectedComponentIn (edgesCover drawing (e :: D))ᶜ x :=
    IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn
      (mem_face hx) fun w hw hw' => (face_subset_exterior _ _ _ hw) (hsub hw')
  exact (mem_inside_iff.1 hin).2.subset h1
theorem encloses_of_isBounded_face [H.Finite] (hd : IsDrawing H drawing)
    (hpoly : ∀ g ∈ E(H), IsPolygonal (edgeArc drawing g)) (h2 : H.IsTwoConnected)
    (hx : x ∈ exterior H drawing) (hb : Bornology.IsBounded (face H drawing x)) :
    Encloses H drawing x := by
  obtain ⟨e, u, v, D, hfc⟩ := face_cycles' hd hpoly h2 x hx
  exact ⟨e, u, v, D, hfc.isCycle, hfc.eq_inside_of_isBounded' hb ▸ mem_face hx⟩
theorem exists_cycle_edgesOutside_lt {H F : Graph Plane β} {e : β} {u v : Plane} {D : List β}
    (hcyc : H.IsCycleThrough e u v D) {D₁ D₂ R : List β} (hperm : (e :: D).Perm (D₁ ++ D₂))
    (hR : ∀ g ∈ R, g ∈ E(F)) (h₁ : ∃ g ∈ D₁, g ∉ E(F)) (h₂ : ∃ g ∈ D₂, g ∉ E(F))
    {e₁ e₂ : β} {u₁ v₁ u₂ v₂ : Plane} {T₁ T₂ : List β}
    (hZ₁ : H.IsCycleThrough e₁ u₁ v₁ T₁) (hZ₂ : H.IsCycleThrough e₂ u₂ v₂ T₂)
    (hp₁ : (e₁ :: T₁).Perm (D₁ ++ R)) (hp₂ : (e₂ :: T₂).Perm (D₂ ++ R))
    (hone : x ∈ inside (edgesCover drawing (e₁ :: T₁)) ∨
      x ∈ inside (edgesCover drawing (e₂ :: T₂))) :
    ∃ (e' : β) (u' v' : Plane) (D' : List β), H.IsCycleThrough e' u' v' D' ∧
      x ∈ inside (edgesCover drawing (e' :: D')) ∧
      (edgesOutside F (e' :: D')).ncard < (edgesOutside F (e :: D)).ncard := by
  have hnodup : (e :: D).Nodup := List.nodup_cons.2 ⟨hcyc.notMem, hcyc.isPath.nodup⟩
  rcases hone with hx | hx
  · exact ⟨e₁, u₁, v₁, T₁, hZ₁, hx, edgesOutside_splice_lt hnodup hperm hp₁ hR h₂⟩
  · exact ⟨e₂, u₂, v₂, T₂, hZ₂, hx,
      edgesOutside_splice_lt hnodup (hperm.trans List.perm_append_comm) hp₂ hR h₁⟩
end Plane
section Chain
variable {β : Type*} {Γ : ℕ → Graph Plane β} {G : Graph Plane β} {drawing : β → ℝ → Plane}
variable {n : ℕ} {x : Plane}
public structure IsPlaneChain (Γ : ℕ → Graph Plane β) (drawing : β → ℝ → Plane) (G : Graph Plane β)
    (n : ℕ) : Prop where
  two_le : 2 ≤ n
  le_ambient : ∀ p ≤ n, Γ p ≤ G
  isDrawing : IsDrawing G drawing
  polygonal : ∀ g ∈ E(G), IsPolygonal (edgeArc drawing g)
  finite : ∀ p ≤ n, (Γ p).Finite
  twoConnected : ∀ p ≤ n, (Γ p).IsTwoConnected
  meet : ∀ p, p + 1 ≤ n → ∃ a b : Plane, a ≠ b ∧ a ∈ V(Γ p) ∧ a ∈ V(Γ (p + 1)) ∧
      b ∈ V(Γ p) ∧ b ∈ V(Γ (p + 1))
  disjoint : ∀ p q, p ≤ n → q ≤ n → p + 1 < q →
      Disjoint (pointSet (Γ p) drawing) (pointSet (Γ q) drawing)
namespace IsPlaneChain
variable {i m p : ℕ}
theorem block_le (h : IsPlaneChain Γ drawing G n) (hm : i + m ≤ n) : chainUnion Γ i m ≤ G :=
  chainUnion_le fun p _ hp' => h.le_ambient p (by omega)
theorem le_block (h : IsPlaneChain Γ drawing G n) (hm : i + m ≤ n) (hp : i ≤ p)
    (hp' : p ≤ i + m) : Γ p ≤ chainUnion Γ i m :=
  le_chainUnion (G := G) (fun q _ hq' => h.le_ambient q (by omega)) hp hp'
theorem block_finite (h : IsPlaneChain Γ drawing G n) (hm : i + m ≤ n) :
    (chainUnion Γ i m).Finite :=
  chainUnion_finite fun p _ hp' => h.finite p (by omega)
theorem block_isDrawing (h : IsPlaneChain Γ drawing G n) (hm : i + m ≤ n) :
    IsDrawing (chainUnion Γ i m) drawing :=
  h.isDrawing.mono (h.block_le hm)
theorem block_polygonal (h : IsPlaneChain Γ drawing G n) (hm : i + m ≤ n) :
    ∀ g ∈ E(chainUnion Γ i m), IsPolygonal (edgeArc drawing g) :=
  fun g hg => h.polygonal g ((h.block_le hm).edgeSet_mono hg)
theorem block_isTwoConnected (h : IsPlaneChain Γ drawing G n) (hm : i + m ≤ n) :
    (chainUnion Γ i m).IsTwoConnected :=
  chainUnion_isTwoConnected (G := G) (fun q _ hq' => h.le_ambient q (by omega))
    (fun q _ hq' => h.twoConnected q (by omega)) fun q _ hq' => h.meet q (by omega)
theorem mem_pointSet_block {z : Plane} (hz : z ∈ pointSet (chainUnion Γ i m) drawing) :
    ∃ p, i ≤ p ∧ p ≤ i + m ∧ z ∈ pointSet (Γ p) drawing := by
  induction m with
  | zero => exact ⟨i, le_rfl, le_rfl, hz⟩
  | succ m ih =>
    rw [chainUnion_succ, pointSet_union, Set.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨p, hp, hp', hzp⟩ := ih hz
      exact ⟨p, hp, by omega, hzp⟩
    · exact ⟨i + m + 1, by omega, by omega, hz⟩
theorem disjoint_block_far (h : IsPlaneChain Γ drawing G n) (hm : i + m + 2 ≤ n) :
    Disjoint (pointSet (chainUnion Γ i m) drawing) (pointSet (Γ (i + m + 2)) drawing) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨q, -, hq', hzq⟩ := mem_pointSet_block hz
  exact Set.disjoint_left.1 (h.disjoint q (i + m + 2) (by omega) (by omega) (by omega)) hzq hz'
theorem disjoint_vertexSet (h : IsPlaneChain Γ drawing G n) {q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
    (hpq : p + 1 < q) : Disjoint V(Γ p) V(Γ q) :=
  (h.disjoint p q hp hq hpq).mono vertexSet_subset_pointSet vertexSet_subset_pointSet
theorem disjoint_edgeSet (h : IsPlaneChain Γ drawing G n) {q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
    (hpq : p + 1 < q) : Disjoint E(Γ p) E(Γ q) := by
  rw [Set.disjoint_left]
  intro g hgp hgq
  have hmem : drawing g 0 ∈ edgeArc drawing g := ⟨0, unitInterval.zero_mem, rfl⟩
  exact Set.disjoint_left.1 (h.disjoint p q hp hq hpq)
    (edgeArc_subset_pointSet hgp hmem) (edgeArc_subset_pointSet hgq hmem)
end IsPlaneChain
public def Descent (Γ : ℕ → Graph Plane β) (drawing : β → ℝ → Plane) (n : ℕ) (x : Plane) : Prop :=
  ∀ (i m : ℕ), i + (m + 2) ≤ n →
    ∀ (e : β) (u v : Plane) (D : List β),
      (chainUnion Γ i (m + 2)).IsCycleThrough e u v D →
      x ∈ inside (edgesCover drawing (e :: D)) →
      (∃ g ∈ e :: D, g ∈ E(Γ (i + m + 2)) ∧ g ∉ E(Γ (i + m + 1))) →
      (∃ g ∈ e :: D, g ∈ E(chainUnion Γ i m) ∧ g ∉ E(Γ (i + m + 1))) →
      ∃ (e' : β) (u' v' : Plane) (D' : List β),
        (chainUnion Γ i (m + 2)).IsCycleThrough e' u' v' D' ∧
          x ∈ inside (edgesCover drawing (e' :: D')) ∧
          (edgesOutside (Γ (i + m + 1)) (e' :: D')).ncard <
            (edgesOutside (Γ (i + m + 1)) (e :: D)).ncard
public def CrosscutExists (Γ : ℕ → Graph Plane β) (drawing : β → ℝ → Plane) (n : ℕ) (x : Plane) :
    Prop :=
  ∀ (i m : ℕ), i + (m + 2) ≤ n →
    ∀ (e : β) (u v : Plane) (D : List β),
      (chainUnion Γ i (m + 2)).IsCycleThrough e u v D →
      x ∈ inside (edgesCover drawing (e :: D)) →
      (∃ g ∈ e :: D, g ∈ E(Γ (i + m + 2)) ∧ g ∉ E(Γ (i + m + 1))) →
      (∃ g ∈ e :: D, g ∈ E(chainUnion Γ i m) ∧ g ∉ E(Γ (i + m + 1))) →
      ∃ (a b : Plane) (R D₁ D₂ : List β),
        IsCycleCrosscut (chainUnion Γ i (m + 2)) (Γ (i + m + 1)) e u v D a b R D₁ D₂
public def OuterOnPairs (Γ : ℕ → Graph Plane β) (drawing : β → ℝ → Plane) (n : ℕ) (x : Plane) : Prop :=
  ∀ p, p + 1 ≤ n → x ∈ exterior (chainUnion Γ p 1) drawing ∧
    ¬ Bornology.IsBounded (face (chainUnion Γ p 1) drawing x)
namespace IsPlaneChain
variable {i m p : ℕ}
theorem not_encloses_pair (hout : OuterOnPairs Γ drawing n x) (hp : p + 1 ≤ n) :
    ¬ Encloses (chainUnion Γ p 1) drawing x := fun henc =>
  (hout p hp).2 (isBounded_face_of_encloses (hout p hp).1 henc)
theorem not_encloses_single (h : IsPlaneChain Γ drawing G n) (hout : OuterOnPairs Γ drawing n x)
    (hp : p ≤ n) : ¬ Encloses (Γ p) drawing x := by
  intro henc
  have hn : 2 ≤ n := h.two_le
  rcases Nat.lt_or_ge p n with hlt | hge
  · exact not_encloses_pair hout (by omega)
      (henc.mono (h.le_block (i := p) (m := 1) (by omega) le_rfl (by omega)))
  ·
    obtain ⟨q, hq⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    obtain rfl : p = q + 1 := by omega
    exact not_encloses_pair hout (by omega)
      (henc.mono (h.le_block (i := q) (m := 1) (by omega) (by omega) (by omega)))
theorem not_encloses (h : IsPlaneChain Γ drawing G n) (hout : OuterOnPairs Γ drawing n x)
    (hdesc : Descent Γ drawing n x) :
    ∀ m i, i + m ≤ n → ¬ Encloses (chainUnion Γ i m) drawing x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact fun i him => h.not_encloses_single hout (by omega)
    | 1 => exact fun i him => not_encloses_pair hout (by omega)
    | (m + 2) =>
      intro i him henc
      have inner : ∀ c (e : β) (u v : Plane) (D : List β),
          (chainUnion Γ i (m + 2)).IsCycleThrough e u v D →
          x ∈ inside (edgesCover drawing (e :: D)) →
          (edgesOutside (Γ (i + m + 1)) (e :: D)).ncard < c → False := by
        intro c
        induction c with
        | zero => exact fun _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)
        | succ c ihc =>
          intro e u v D hcyc hin hlt
          have hmem : ∀ g ∈ e :: D, ∃ q, i ≤ q ∧ q ≤ i + (m + 2) ∧ g ∈ E(Γ q) := fun g hg =>
            mem_edgeSet_chainUnion.1 (hcyc.mem_edgeSet_cons hg)
          have hA : ∃ g ∈ e :: D, g ∈ E(Γ (i + m + 2)) ∧ g ∉ E(Γ (i + m + 1)) := by
            by_contra hcon
            push Not at hcon
            have hE : ∀ g ∈ e :: D, g ∈ E(chainUnion Γ i (m + 1)) := by
              intro g hg
              obtain ⟨q, hq, hq', hgq⟩ := hmem g hg
              rcases Nat.lt_or_ge q (i + m + 2) with hlt' | hge'
              · exact mem_edgeSet_chainUnion.2 ⟨q, hq, by omega, hgq⟩
              · obtain rfl : q = i + m + 2 := by omega
                exact mem_edgeSet_chainUnion.2
                  ⟨i + m + 1, by omega, by omega, hcon g hg hgq⟩
            exact ih (m + 1) (by omega) i (by omega)
              ⟨e, u, v, D, hcyc.anti (left_le_union _ _) hE, hin⟩
          have hB : ∃ g ∈ e :: D, g ∈ E(chainUnion Γ i m) ∧ g ∉ E(Γ (i + m + 1)) := by
            by_contra hcon
            push Not at hcon
            have hpair : chainUnion Γ (i + m + 1) 1 ≤ chainUnion Γ i (m + 2) :=
              chainUnion_le fun q hq hq' =>
                h.le_block him (by omega) (by omega)
            have hE : ∀ g ∈ e :: D, g ∈ E(chainUnion Γ (i + m + 1) 1) := by
              intro g hg
              obtain ⟨q, hq, hq', hgq⟩ := hmem g hg
              rcases Nat.lt_or_ge q (i + m + 1) with hlt' | hge'
              · exact mem_edgeSet_chainUnion.2 ⟨i + m + 1, by omega, by omega,
                  hcon g hg (mem_edgeSet_chainUnion.2 ⟨q, hq, by omega, hgq⟩)⟩
              · exact mem_edgeSet_chainUnion.2 ⟨q, by omega, by omega, hgq⟩
            exact ih 1 (by omega) (i + m + 1) (by omega)
              ⟨e, u, v, D, hcyc.anti hpair hE, hin⟩
          obtain ⟨e', u', v', D', hcyc', hin', hlt'⟩ := hdesc i m him e u v D hcyc hin hA hB
          exact ihc e' u' v' D' hcyc' hin' (by omega)
      obtain ⟨e, u, v, D, hcyc, hin⟩ := henc
      exact inner _ e u v D hcyc hin (Nat.lt_succ_self _)
theorem mem_exterior_chain (h : IsPlaneChain Γ drawing G n) (hout : OuterOnPairs Γ drawing n x) :
    x ∈ exterior (chainUnion Γ 0 n) drawing := by
  intro hx
  have hn : 2 ≤ n := h.two_le
  obtain ⟨p, -, hp, hxp⟩ := mem_pointSet_block hx
  have key : ∀ q, q + 1 ≤ n → x ∉ pointSet (Γ q) drawing ∧ x ∉ pointSet (Γ (q + 1)) drawing := by
    intro q hq
    have := (hout q hq).1
    rw [exterior, chainUnion_one, Set.mem_compl_iff, pointSet_union] at this
    exact ⟨fun hc => this (Or.inl hc), fun hc => this (Or.inr hc)⟩
  rcases Nat.lt_or_ge p n with hlt | hge
  · exact (key p (by omega)).1 hxp
  · obtain ⟨q, hq⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    obtain rfl : p = q + 1 := by omega
    exact (key q (by omega)).2 hxp
theorem outer_chain (h : IsPlaneChain Γ drawing G n) (hout : OuterOnPairs Γ drawing n x)
    (hdesc : Descent Γ drawing n x) :
    x ∈ exterior (chainUnion Γ 0 n) drawing ∧
      ¬ Bornology.IsBounded (face (chainUnion Γ 0 n) drawing x) := by
  have hext := h.mem_exterior_chain hout
  refine ⟨hext, fun hb => ?_⟩
  haveI : (chainUnion Γ 0 n).Finite := h.block_finite (i := 0) (m := n) (by omega)
  exact h.not_encloses hout hdesc n 0 (by omega)
    (encloses_of_isBounded_face (h.block_isDrawing (by omega)) (h.block_polygonal (by omega))
      (h.block_isTwoConnected (by omega)) hext hb)
end IsPlaneChain
end Chain
end Graph
end


-- === MOD: Schoenflies.CrosscutEncloses ===
section
open Bornology Set
namespace Schoenflies
theorem two_arcs_inter_of_union {C A₁ A₂ : Set Plane} {p q : Plane} (hC : IsJordanCurve C)
    (hA1 : IsArcBetween A₁ p q) (hA2 : IsArcBetween A₂ p q) (hunion : A₁ ∪ A₂ = C) :
    A₁ ∩ A₂ = {p, q} := by
  have hpq : p ≠ q := hA1.ne
  have hpC : p ∈ C := by rw [← hunion]; exact Or.inl hA1.left_mem
  have hqC : q ∈ C := by rw [← hunion]; exact Or.inl hA1.right_mem
  obtain ⟨B₁, B₂, hB1, hB2, hBunion, hBinter⟩ := hC.two_arcs hpC hqC hpq
  have hB1C : B₁ ⊆ C := by rw [← hBunion]; exact Set.subset_union_left
  have hB2C : B₂ ⊆ C := by rw [← hBunion]; exact Set.subset_union_right
  have hA1C : A₁ ⊆ C := by rw [← hunion]; exact Set.subset_union_left
  have hA2C : A₂ ⊆ C := by rw [← hunion]; exact Set.subset_union_right
  have key : ∀ A : Set Plane, IsArcBetween A p q → A ⊆ C → A ⊆ B₁ ∨ A ⊆ B₂ := by
    intro A hAar hAC
    obtain ⟨hconn, hne⟩ := hAar.preconnected_diff
    have hsub : A \ {p, q} ⊆ B₁ᶜ ∪ B₂ᶜ := by
      intro w hw
      by_cases h1 : w ∈ B₁
      · by_cases h2 : w ∈ B₂
        · exact absurd (show w ∈ ({p, q} : Set Plane) by rw [← hBinter]; exact ⟨h1, h2⟩) hw.2
        · exact Or.inr h2
      · exact Or.inl h1
    have hnone : ¬ ((A \ {p, q}) ∩ (B₁ᶜ ∩ B₂ᶜ)).Nonempty := by
      rintro ⟨w, hw, h1, h2⟩
      have hwC : w ∈ C := hAC hw.1
      rw [← hBunion] at hwC
      exact hwC.elim h1 h2
    have hends : ∀ B : Set Plane, p ∈ B → q ∈ B → A \ {p, q} ⊆ B → A ⊆ B := by
      intro B hpB hqB hsub' w hw
      by_cases hwpq : w ∈ ({p, q} : Set Plane)
      · rcases hwpq with rfl | rfl
        exacts [hpB, hqB]
      · exact hsub' ⟨hw, hwpq⟩
    by_cases hcase : ((A \ {p, q}) ∩ B₁ᶜ).Nonempty
    · refine Or.inr (hends B₂ hB2.left_mem hB2.right_mem fun w hw => ?_)
      by_contra hwB2
      exact hnone (hconn _ _ hB1.isArc.isClosed.isOpen_compl hB2.isArc.isClosed.isOpen_compl
        hsub hcase ⟨w, hw, hwB2⟩)
    · refine Or.inl (hends B₁ hB1.left_mem hB1.right_mem fun w hw => ?_)
      by_contra hwB1
      exact hcase ⟨w, hw, hwB1⟩
  have hbig : ∀ A : Set Plane, IsArcBetween A p q → ¬ A ⊆ ({p, q} : Set Plane) := by
    intro A hAar hsub
    obtain ⟨-, w, hw⟩ := hAar.preconnected_diff
    exact hw.2 (hsub hw.1)
  have hclash : ∀ B B' : Set Plane, B ∪ B' = C → B ∩ B' = {p, q} → IsArcBetween B' p q →
      A₁ ⊆ B → A₂ ⊆ B → False := by
    intro B B' hBB hBBi hB' h1 h2
    refine hbig B' hB' fun w hw => ?_
    rw [← hBBi]
    have hwC : w ∈ C := by rw [← hBB]; exact Or.inr hw
    rw [← hunion] at hwC
    exact hwC.elim (fun h => ⟨h1 h, hw⟩) fun h => ⟨h2 h, hw⟩
  have hfill : ∀ X Y X' Y' : Set Plane, X ∪ Y = C → X' ∩ Y' = {p, q} → X' ⊆ C →
      p ∈ X → q ∈ X → X ⊆ X' → Y ⊆ Y' → X = X' := by
    intro X Y X' Y' hXY hX'Y'i hX'C hpX hqX hXX hYY
    refine Set.Subset.antisymm hXX fun w hw => ?_
    have hwC : w ∈ C := hX'C hw
    rw [← hXY] at hwC
    rcases hwC with h | h
    · exact h
    · have hwpq : w ∈ ({p, q} : Set Plane) := by rw [← hX'Y'i]; exact ⟨hw, hYY h⟩
      rcases hwpq with rfl | rfl
      exacts [hpX, hqX]
  rcases key A₁ hA1 hA1C with h1 | h1 <;> rcases key A₂ hA2 hA2C with h2 | h2
  · exact absurd (hclash B₁ B₂ hBunion hBinter hB2 h1 h2) (by simp)
  · rw [hfill A₁ A₂ B₁ B₂ hunion hBinter hB1C hA1.left_mem hA1.right_mem h1 h2,
      hfill A₂ A₁ B₂ B₁ (by rw [Set.union_comm]; exact hunion)
        (by rw [Set.inter_comm]; exact hBinter) hB2C hA2.left_mem hA2.right_mem h2 h1]
    exact hBinter
  · rw [hfill A₁ A₂ B₂ B₁ hunion (by rw [Set.inter_comm]; exact hBinter) hB2C
        hA1.left_mem hA1.right_mem h1 h2,
      hfill A₂ A₁ B₁ B₂ (by rw [Set.union_comm]; exact hunion) hBinter hB1C
        hA2.left_mem hA2.right_mem h2 h1, Set.inter_comm]
    exact hBinter
  · exact absurd (hclash B₂ B₁ (by rw [Set.union_comm]; exact hBunion)
      (by rw [Set.inter_comm]; exact hBinter) hB1 h1 h2) (by simp)
theorem crosscut_inside_at_least_one {J A₁ A₂ P : Set Plane} {p q x : Plane}
    (hJ : IsJordanCurve J) (hJpoly : IsPolygonal J) (hPpoly : IsPolygonal P)
    (hA1 : IsArcBetween A₁ p q) (hA2 : IsArcBetween A₂ p q) (hunion : A₁ ∪ A₂ = J)
    (hParc : IsArcBetween P p q) (hPJ : P ∩ J = {p, q})
    (hx : x ∈ inside J) (hxP : x ∉ P) :
    x ∈ inside (A₁ ∪ P) ∨ x ∈ inside (A₂ ∪ P) := by
  have hpq : p ≠ q := hA1.ne
  have hinter : A₁ ∩ A₂ = {p, q} := two_arcs_inter_of_union hJ hA1 hA2 hunion
  have hpJ : p ∈ J := by rw [← hunion]; exact Or.inl hA1.left_mem
  have hqJ : q ∈ J := by rw [← hunion]; exact Or.inl hA1.right_mem
  obtain ⟨m, C, a, k, hcar, hva, hvb, hk1, hk2⟩ := exists_prePolygon_split hJ hJpoly hpJ hqJ hpq
  have hk3 : k ≤ m + 3 := by omega
  have hDunion : C.arc a k ∪ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = J := by
    rw [C.arc_union a hk3, hcar]
  have hDinter : C.arc a k ∩ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) = {p, q} := by
    rw [C.arc_inter a hk1 hk2, hva, hvb]
  have hD1n : ¬ C.arc a k ⊆ ({p, q} : Set Plane) := by
    rw [← hva, ← hvb]; exact C.arc_not_subset_endpoints a hk1 hk2
  have hD2n : ¬ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ⊆ ({p, q} : Set Plane) := by
    have h := C.arc_not_subset_endpoints (a + (k : ZMod (m + 3))) (k := m + 3 - k)
      (by omega) (by omega)
    rw [zmod_add_sub_cancel hk3 a, hva, hvb, Set.pair_comm q p] at h
    exact h
  have hids := two_arcs_unique_of_isClosed hunion hinter hDunion hDinter hA1 hA2
    (C.isCompact_arc a k).isClosed (C.isCompact_arc _ _).isClosed hD1n hD2n
  have harc1 : IsArcBetween (C.arc a k) p q := by
    rcases hids with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact e1 ▸ hA1
    · exact e2 ▸ hA2
  have harc2 : IsArcBetween (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k)) p q := by
    rcases hids with ⟨-, e2⟩ | ⟨e1, -⟩
    · exact e2 ▸ hA2
    · exact e1 ▸ hA1
  have hD1J : C.arc a k ⊆ J := by rw [← hcar]; exact C.arc_subset_carrier a k
  have hD2J : C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ⊆ J := by
    rw [← hcar]; exact C.arc_subset_carrier _ _
  obtain ⟨ws, hwsne, hwhead, hwlast, hwpoly⟩ := hParc.exists_poly_eq hPpoly hpq
  obtain ⟨ws', hwsne', hwhead', hwlast', hwpoly'⟩ := hParc.reverse.exists_poly_eq hPpoly hpq.symm
  have hKcover : cover (segsOf ws) = P := by
    rw [cover_segsOf_eq (a := p) (b := q) (by rw [hwpoly]; exact hParc.left_mem)
      (by rw [hwpoly]; exact hParc.right_mem) hpq, hwpoly]
  have hKchain : IsChainFrom (segsOf ws) p q := by
    have h := isChainFrom_segsOf ws hwsne
    rwa [hwhead, hwlast] at h
  have hpolyD1P : IsPolygonal (C.arc a k ∪ P) :=
    ⟨C.arcList a k ++ ws', by
      rw [poly_append_of_eq (C.arcList_ne_nil a k) hwsne'
          (by rw [PrePolygon.getLast_arcList k C a, hvb, hwhead']),
        PrePolygon.poly_arcList_of_pos C a hk1, hwpoly']⟩
  have hpolyD2P : IsPolygonal (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) :=
    ⟨C.arcList (a + (k : ZMod (m + 3))) (m + 3 - k) ++ ws, by
      rw [poly_append_of_eq (C.arcList_ne_nil _ _) hwsne
          (by rw [PrePolygon.getLast_arcList (m + 3 - k) C _, zmod_add_sub_cancel hk3 a, hva,
            hwhead]),
        PrePolygon.poly_arcList_of_pos C _ (by omega : 1 ≤ m + 3 - k), hwpoly]⟩
  have hmeetP : ∀ (S : Set Plane), S ⊆ J → ∀ w ∈ S, w ∈ P → w = p ∨ w = q := by
    intro S hSJ w hw hwP
    have hmem : w ∈ ({p, q} : Set Plane) := by rw [← hPJ]; exact ⟨hwP, hSJ hw⟩
    simpa using hmem
  have hJ1 : IsSeparating (C.arc a k ∪ P) :=
    isSeparating_of_isJordanCurve (isJordanCurve_union harc1 hParc (hmeetP _ hD1J)) hpolyD1P
  have hJ2 : IsSeparating (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) :=
    isSeparating_of_isJordanCurve (isJordanCurve_union harc2 hParc (hmeetP _ hD2J)) hpolyD2P
  obtain ⟨u, hu, hlev⟩ := exists_direction_hgt_ne (C.pieces ++ segsOf ws) (by
    intro Q hQ
    rcases List.mem_append.1 hQ with h | h
    · exact C.pieces_nondeg Q h
    · exact segsOf_nondeg ws Q h)
  have hlevC : ∀ Q ∈ C.pieces, hgt u Q.1 ≠ hgt u Q.2 :=
    fun Q hQ => hlev Q (List.mem_append_left _ hQ)
  have hlevK : ∀ Q ∈ segsOf ws, hgt u Q.1 ≠ hgt u Q.2 :=
    fun Q hQ => hlev Q (List.mem_append_right _ hQ)
  have hlev1 : ∀ Q ∈ C.arcPieces a k ++ segsOf ws, hgt u Q.1 ≠ hgt u Q.2 :=
    hgt_ne_append (PrePolygon.arcPieces_hgt_ne hlevC) hlevK
  have hlev2 : ∀ Q ∈ C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws,
      hgt u Q.1 ≠ hgt u Q.2 := hgt_ne_append (PrePolygon.arcPieces_hgt_ne hlevC) hlevK
  have hchain1 : IsChainFrom (C.arcPieces a k) p q := by
    have h := C.isChainFrom_arcPieces a k
    rwa [hva, hvb] at h
  have hchain2 : IsChainFrom (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k)) q p := by
    have h := C.isChainFrom_arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k)
    rw [zmod_add_sub_cancel hk3 a] at h
    rwa [hva, hvb] at h
  have hclosed1 : IsClosedChain (C.arcPieces a k ++ segsOf ws) :=
    hchain1.isClosedChain_append hKchain
  have hclosed2 : IsClosedChain
      (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) :=
    isChainFrom_self_iff.1 (hchain2.append hKchain)
  have hcov1 : cover (C.arcPieces a k ++ segsOf ws) = C.arc a k ∪ P := by
    rw [cover_append, hKcover]
    rfl
  have hcov2 : cover (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws)
      = C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P := by
    rw [cover_append, hKcover]
    rfl
  have hsplit : ∀ w : Plane,
      parity u (C.arcPieces a k ++ segsOf ws) w
        + parity u (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) w
        = parity u C.pieces w :=
    fun w => parity_split u (C.sameEdges_arcPieces_split a hk3) (List.Perm.refl _)
      (List.Perm.refl _) w
  have main : x ∈ inside (C.arc a k ∪ P) ∨
      x ∈ inside (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hn1, hn2⟩ := hcon
    have hxJ : x ∉ J := (mem_inside_iff.1 hx).1
    have hx1 : x ∉ C.arc a k ∪ P := by
      rintro (h | h)
      exacts [hxJ (hD1J h), hxP h]
    have hx2 : x ∉ C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P := by
      rintro (h | h)
      exacts [hxJ (hD2J h), hxP h]
    have hout1 : x ∈ outside (C.arc a k ∪ P) := by
      have hm : x ∈ inside (C.arc a k ∪ P) ∪ outside (C.arc a k ∪ P) := by
        rw [inside_union_outside]; exact hx1
      exact hm.resolve_left hn1
    have hout2 : x ∈ outside (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) := by
      have hm : x ∈ inside (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) ∪
          outside (C.arc (a + (k : ZMod (m + 3))) (m + 3 - k) ∪ P) := by
        rw [inside_union_outside]; exact hx2
      exact hm.resolve_left hn2
    have hp1 : parity u (C.arcPieces a k ++ segsOf ws) x = 0 :=
      parity_eq_zero_of_mem_outside_cover hu hlev1 hclosed1 (by rw [hcov1]; exact hJ1)
        (by rw [hcov1]; exact hout1)
    have hp2 : parity u (C.arcPieces (a + (k : ZMod (m + 3))) (m + 3 - k) ++ segsOf ws) x = 0 :=
      parity_eq_zero_of_mem_outside_cover hu hlev2 hclosed2 (by rw [hcov2]; exact hJ2)
        (by rw [hcov2]; exact hout2)
    have hkey := hsplit x
    rw [hp1, hp2, C.parity_eq_one_of_mem_inside hu hlevC
      (show x ∈ inside C.carrier by rw [hcar]; exact hx)] at hkey
    exact absurd hkey (by decide)
  rcases hids with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact main
  · rw [e1, e2]; exact main.symm
end Schoenflies
namespace Graph
open scoped Graph
open Schoenflies
variable {β : Type*} {H F : Graph Plane β} {drawing : β → ℝ → Plane}
theorem IsDrawing.mem_edgesCover_of_mem_walkVertices (h : IsDrawing H drawing) {u v y : Plane}
    {W : List β} (hW : H.IsWalk u W v) (hne : W ≠ []) (hy : y ∈ H.walkVertices u W) :
    y ∈ edgesCover drawing W := by
  rcases mem_walkVertices_iff.1 hy with rfl | ⟨g, hg, hinc⟩
  · exact hW.left_mem_edgesCover h hne
  · exact mem_edgesCover hg (h.inc_mem_edgeArc hinc)
public def CrosscutEnclosesOff (drawing : β → ℝ → Plane) (x : Plane) : Prop :=
  ∀ (H F : Graph Plane β), H.Finite → IsDrawing H drawing →
    (∀ g ∈ E(H), IsPolygonal (edgeArc drawing g)) → x ∈ exterior H drawing →
    ∀ (e : β) (u v a b : Plane) (D R D₁ D₂ : List β),
      H.IsCycleThrough e u v D → IsCycleCrosscut H F e u v D a b R D₁ D₂ →
      x ∈ inside (edgesCover drawing (e :: D)) →
      ∀ (e₁ e₂ : β) (u₁ v₁ u₂ v₂ : Plane) (T₁ T₂ : List β),
        H.IsCycleThrough e₁ u₁ v₁ T₁ → H.IsCycleThrough e₂ u₂ v₂ T₂ →
        (e₁ :: T₁).Perm (D₁ ++ R) → (e₂ :: T₂).Perm (D₂ ++ R) →
        x ∈ inside (edgesCover drawing (e₁ :: T₁)) ∨
          x ∈ inside (edgesCover drawing (e₂ :: T₂))
theorem crosscutEnclosesOff (drawing : β → ℝ → Plane) (x : Plane) :
    CrosscutEnclosesOff drawing x := by
  intro H F _ hd hpoly hxext e u v a b D R D₁ D₂ hcyc hcc hin e₁ e₂ u₁ v₁ u₂ v₂ T₁ T₂ _ _ hp₁ hp₂
  have hab : a ≠ b := hcc.ne
  have hRne : R ≠ [] := hcc.isPath.ne_nil hab
  have hD1ne : D₁ ≠ [] := hcc.arc₁.ne_nil hab
  have hD2ne : D₂ ≠ [] := hcc.arc₂.ne_nil hab.symm
  have hDne : D ≠ [] := fun h0 =>
    hd.ne_of_isLink hcyc.isLink (h0 ▸ hcyc.isPath.isWalk).eq_of_nil
  have hJcurve : IsJordanCurve (edgesCover drawing (e :: D)) := hd.cycle_isJordanCurve hcyc
  have hJpoly : IsPolygonal (edgesCover drawing (e :: D)) :=
    hd.isPolygonal_edgesCover hpoly hcyc.isWalk_cons (List.cons_ne_nil _ _)
  have hPpoly : IsPolygonal (edgesCover drawing R) :=
    hd.isPolygonal_edgesCover hpoly hcc.isPath.isWalk hRne
  have hA1 : IsArcBetween (edgesCover drawing D₁) a b := hd.path_isArcBetween hcc.arc₁ hD1ne
  have hA2 : IsArcBetween (edgesCover drawing D₂) a b :=
    (hd.path_isArcBetween hcc.arc₂ hD2ne).reverse
  have hParc : IsArcBetween (edgesCover drawing R) a b := hd.path_isArcBetween hcc.isPath hRne
  have hunion : edgesCover drawing D₁ ∪ edgesCover drawing D₂ = edgesCover drawing (e :: D) := by
    rw [← edgesCover_append]
    exact edgesCover_perm hcc.split
  have hcut : ∀ y : Plane, y ∈ H.walkVertices u D → y ∈ edgesCover drawing (e :: D) := by
    intro y hy
    exact edgesCover_mono (fun g hg => List.mem_cons_of_mem _ hg)
      (hd.mem_edgesCover_of_mem_walkVertices hcyc.isPath.isWalk hDne hy)
  have hPJ : edgesCover drawing R ∩ edgesCover drawing (e :: D) = {a, b} := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨hzR, hzJ⟩ := hz
      obtain ⟨g, hg, hzg⟩ := mem_edgesCover_iff.1 hzR
      obtain ⟨g', hg', hzg'⟩ := mem_edgesCover_iff.1 hzJ
      have hne : g ≠ g' := by
        rintro rfl
        refine hcc.edges_new g hg ?_
        rcases List.mem_cons.1 hg' with rfl | h
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ h
      obtain ⟨-, hincg, hincg'⟩ := hd.edge_inter (hcc.isPath.edge_mem hg)
        (hcyc.mem_edgeSet_cons hg') hne hzg hzg'
      have hzR' : z ∈ H.walkVertices a R := mem_walkVertices_of_mem_covered ⟨g, hg, hincg⟩
      have hzD : z ∈ H.walkVertices u D := by
        rcases List.mem_cons.1 hg' with rfl | h
        · rcases hincg'.eq_or_eq_of_isLink hcyc.isLink with rfl | rfl
          · exact mem_walkVertices_self
          · exact hcyc.isPath.target_mem_walkVertices
        · exact mem_walkVertices_of_mem_covered ⟨g', h, hincg'⟩
      rcases eq_or_ne z a with rfl | hza
      · exact Set.mem_insert _ _
      rcases eq_or_ne z b with rfl | hzb
      · exact Set.mem_insert_of_mem _ rfl
      exact absurd hzD (hcc.interior z hzR' hza hzb)
    · rintro z (rfl | rfl)
      · exact ⟨hParc.left_mem, hcut z hcc.mem_left⟩
      · exact ⟨hParc.right_mem, hcut z hcc.mem_right⟩
  have hxP : x ∉ edgesCover drawing R := fun hxR =>
    hxext (edgesCover_subset_pointSet (fun g hg => hcc.isPath.edge_mem hg) hxR)
  have hmain := crosscut_inside_at_least_one hJcurve hJpoly hPpoly hA1 hA2 hunion hParc hPJ
    hin hxP
  have hc₁ : edgesCover drawing (e₁ :: T₁) = edgesCover drawing D₁ ∪ edgesCover drawing R := by
    rw [edgesCover_perm hp₁, edgesCover_append]
  have hc₂ : edgesCover drawing (e₂ :: T₂) = edgesCover drawing D₂ ∪ edgesCover drawing R := by
    rw [edgesCover_perm hp₂, edgesCover_append]
  rw [hc₁, hc₂]
  exact hmain
namespace IsPlaneChain
variable {Γ : ℕ → Graph Plane β} {G : Graph Plane β} {n : ℕ} {x : Plane}
theorem descent_of_crosscutOff (h : IsPlaneChain Γ drawing G n)
    (hout : OuterOnPairs Γ drawing n x) (hce : CrosscutExists Γ drawing n x)
    (hcen : CrosscutEnclosesOff drawing x) : Descent Γ drawing n x := by
  have hext : x ∈ exterior (chainUnion Γ 0 n) drawing := h.mem_exterior_chain hout
  intro i m him e u v D hcyc hin hA hB
  have hblock : chainUnion Γ i (m + 2) ≤ chainUnion Γ 0 n :=
    chainUnion_le fun p _ hp' =>
      h.le_block (i := 0) (m := n) (by omega) (Nat.zero_le p) (by omega)
  have hxb : x ∈ exterior (chainUnion Γ i (m + 2)) drawing :=
    fun hx => hext (pointSet_mono hblock hx)
  obtain ⟨a, b, R, D₁, D₂, hcc⟩ := hce i m him e u v D hcyc hin hA hB
  obtain ⟨e₁, e₂, u₁, v₁, u₂, v₂, T₁, T₂, hc₁, hc₂, hp₁, hp₂⟩ := exists_spliced_cycles hcyc hcc
  exact exists_cycle_edgesOutside_lt hcyc hcc.split.symm hcc.edges_mem hcc.outside₁ hcc.outside₂
    hc₁ hc₂ hp₁ hp₂
    (hcen _ _ (h.block_finite him) (h.block_isDrawing him) (h.block_polygonal him) hxb
      e u v a b D R D₁ D₂ hcyc hcc hin e₁ e₂ u₁ v₁ u₂ v₂ T₁ T₂ hc₁ hc₂ hp₁ hp₂)
theorem outer_chain_of_crosscutExists (h : IsPlaneChain Γ drawing G n)
    (hout : OuterOnPairs Γ drawing n x) (hce : CrosscutExists Γ drawing n x) :
    x ∈ exterior (chainUnion Γ 0 n) drawing ∧
      ¬ IsBounded (face (chainUnion Γ 0 n) drawing x) :=
  h.outer_chain hout (h.descent_of_crosscutOff hout hce (crosscutEnclosesOff drawing x))
end IsPlaneChain
end Graph
end


-- === MOD: Schoenflies.CrosscutExists ===
section
open Set Schoenflies
open scoped Graph
namespace Graph
section General
variable {α β : Type*} {G : Graph α β}
theorem IsPath.split_at_edge {u v : α} {W : List β} {g : β} (h : G.IsPath u W v) (hg : g ∈ W) :
    ∃ (W₁ W₂ : List β) (c d : α), W = W₁ ++ g :: W₂ ∧ G.IsPath u W₁ c ∧ G.IsLink g c d ∧
      G.IsPath d W₂ v ∧ c ∉ G.walkVertices d W₂ ∧
      ∀ z ∈ G.walkVertices u W₁, z ∈ G.walkVertices c (g :: W₂) → z = c := by
  induction h with
  | nil => simp at hg
  | @cons u w v f W hl hW hfresh ih =>
    rcases List.mem_cons.1 hg with rfl | hg'
    · exact ⟨[], W, u, w, rfl, .nil hl.left_mem, hl, hW, hfresh, fun z hz _ => by simpa using hz⟩
    obtain ⟨W₁, W₂, c, d, hWeq, h₁, hlg, h₂, hcd, hmeet⟩ := ih hg'
    have hsub₁ : W₁ ⊆ W := by rw [hWeq]; exact List.subset_append_left _ _
    have hsub₂ : g :: W₂ ⊆ W := by rw [hWeq]; exact List.subset_append_right _ _
    refine ⟨f :: W₁, W₂, c, d, by rw [hWeq]; rfl,
      .cons hl h₁ fun hmem => hfresh (walkVertices_mono hsub₁ hmem), hlg, h₂, hcd,
      fun z hz hz' => ?_⟩
    rcases mem_walkVertices_cons hl hz with hzu | hz''
    ·
      exfalso
      subst hzu
      refine hfresh ?_
      rcases mem_walkVertices_iff.1 hz' with heq | hcov
      · rw [heq]; exact walkVertices_mono hsub₁ h₁.target_mem_walkVertices
      · exact mem_walkVertices_of_mem_covered (coveredVertices_mono hsub₂ hcov)
    · exact hmeet z hz'' hz'
theorem IsCycleThrough.rotate {e g : β} {u v : α} {D : List β} (hc : G.IsCycleThrough e u v D)
    (hg : g ∈ e :: D) :
    ∃ (c d : α) (W : List β), G.IsCycleThrough g c d W ∧ (g :: W).Perm (e :: D) := by
  rcases List.mem_cons.1 hg with rfl | hgD
  · exact ⟨u, v, D, hc, List.Perm.refl _⟩
  obtain ⟨A, B, c, d, hD, hA, hlg, hB, hcd, hmeet⟩ := hc.isPath.split_at_edge hgD
  have hne : c ≠ d := fun hh => hcd (hh ▸ mem_walkVertices_self)
  have hY : G.IsPath c [g] d := IsPath.single hlg hne
  have hM2 : ∀ z ∈ G.walkVertices c [g], z ∈ G.walkVertices d B → z = d := by
    intro z hz hz'
    rcases mem_walkVertices_iff.1 hz with rfl | ⟨f, hf, hinc⟩
    · exact absurd hz' hcd
    obtain rfl : f = g := by simpa using hf
    rcases hinc.eq_or_eq_of_isLink hlg with rfl | rfl
    · exact absurd hz' hcd
    · rfl
  obtain ⟨hpath, hperm, -⟩ :=
    hc.split_aux (X := A) (Y := [g]) (Z := B) (by rw [hD]; rfl) hA hY hB hne hmeet hM2
  have hnodup : (A ++ g :: B).Nodup := hD ▸ hc.isPath.nodup
  obtain ⟨-, hnd, -⟩ := List.nodup_append.1 hnodup
  have hgB : g ∉ B := (List.nodup_cons.1 hnd).1
  have hgA : g ∉ A := fun hmem =>
    List.disjoint_of_nodup_append hnodup hmem List.mem_cons_self
  have hge : g ≠ e := fun hh => hc.notMem (hh ▸ hgD)
  refine ⟨d, c, B ++ e :: A, ⟨hlg.symm, hpath, ?_⟩, hperm⟩
  simp only [List.mem_append, List.mem_cons, not_or]
  exact ⟨hgB, hge, hgA⟩
theorem IsCycleThrough.mem_walkVertices_of_inc {e f : β} {u v z : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) (hf : f ∈ e :: D) (hz : G.Inc f z) :
    z ∈ G.walkVertices u D := by
  rcases List.mem_cons.1 hf with rfl | hfD
  · rcases hz.eq_or_eq_of_isLink hc.isLink with rfl | rfl
    · exact mem_walkVertices_self
    · exact hc.isPath.target_mem_walkVertices
  · exact mem_walkVertices_of_mem_covered ⟨f, hfD, hz⟩
theorem IsCycleThrough.split_at_edges {e g₁ g₂ : β} {u v : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) (hg₁ : g₁ ∈ e :: D) (hg₂ : g₂ ∈ e :: D) (hne : g₁ ≠ g₂) :
    ∃ (p p' q q' : α) (W₁ W₂ : List β),
      G.IsLink g₁ p' p ∧ G.IsPath p W₁ q ∧ G.IsLink g₂ q q' ∧ G.IsPath q' W₂ p' ∧
        (g₁ :: (W₁ ++ g₂ :: W₂)).Perm (e :: D) ∧
        Disjoint (G.walkVertices p W₁) (G.walkVertices q' W₂) ∧
        G.walkVertices u D = G.walkVertices p W₁ ∪ G.walkVertices q' W₂ := by
  obtain ⟨p, p', Wc, hrot, hrperm⟩ := hc.rotate hg₁
  have hg₂c : g₂ ∈ Wc := by
    rcases List.mem_cons.1 (hrperm.mem_iff.2 hg₂) with rfl | hmem
    · exact absurd rfl hne
    · exact hmem
  obtain ⟨W₁, W₂, q, q', hWc, hW₁, hlg₂, hW₂, hqfresh, hmeet⟩ := hrot.isPath.split_at_edge hg₂c
  have hperm : (g₁ :: (W₁ ++ g₂ :: W₂)).Perm (e :: D) := by rw [← hWc]; exact hrperm
  have hsub : G.walkVertices q' W₂ ⊆ G.walkVertices q (g₂ :: W₂) := by
    intro z hz
    rcases mem_walkVertices_iff.1 hz with rfl | hcov
    · exact mem_walkVertices_of_mem_covered ⟨g₂, List.mem_cons_self, hlg₂.inc_right⟩
    · exact mem_walkVertices_of_mem_covered (coveredVertices_mono (List.subset_cons_self _ _) hcov)
  have hdisj : Disjoint (G.walkVertices p W₁) (G.walkVertices q' W₂) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain rfl : z = q := hmeet z hz₁ (hsub hz₂)
    exact hqfresh hz₂
  have hmemC : ∀ (f : β) (z : α), f ∈ e :: D → G.Inc f z → z ∈ G.walkVertices u D :=
    fun _ _ hf hz => hc.mem_walkVertices_of_inc hf hz
  refine ⟨p, p', q, q', W₁, W₂, hrot.isLink.symm, hW₁, hlg₂, hW₂, hperm, hdisj,
    Set.Subset.antisymm (fun z hz => ?_) (Set.union_subset (fun z hz => ?_) fun z hz => ?_)⟩
  ·
    have hcov : z ∈ G.coveredVertices (e :: D) := by
      rcases mem_walkVertices_iff.1 hz with rfl | hcov
      · exact ⟨e, List.mem_cons_self, hc.isLink.inc_left⟩
      · exact coveredVertices_mono (List.subset_cons_self _ _) hcov
    obtain ⟨f, hf, hinc⟩ := hcov
    rcases List.mem_cons.1 (hperm.mem_iff.2 hf) with rfl | hf'
    · rcases hinc.eq_or_eq_of_isLink hrot.isLink with rfl | rfl
      · exact Or.inl mem_walkVertices_self
      · exact Or.inr hW₂.target_mem_walkVertices
    rcases List.mem_append.1 hf' with hf'' | hf''
    · exact Or.inl (mem_walkVertices_of_mem_covered ⟨f, hf'', hinc⟩)
    rcases List.mem_cons.1 hf'' with rfl | hf'''
    · rcases hinc.eq_or_eq_of_isLink hlg₂ with rfl | rfl
      · exact Or.inl hW₁.target_mem_walkVertices
      · exact Or.inr mem_walkVertices_self
    · exact Or.inr (mem_walkVertices_of_mem_covered ⟨f, hf''', hinc⟩)
  · rcases mem_walkVertices_iff.1 hz with heq | ⟨f, hf, hinc⟩
    · rw [heq]; exact hmemC g₁ p hg₁ hrot.isLink.inc_left
    · exact hmemC f z (hperm.mem_iff.1 (List.mem_cons_of_mem _ (List.mem_append_left _ hf))) hinc
  · rcases mem_walkVertices_iff.1 hz with heq | ⟨f, hf, hinc⟩
    · rw [heq]; exact hmemC g₂ q' hg₂ hlg₂.inc_right
    · exact hmemC f z (hperm.mem_iff.1
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hf)))) hinc
theorem exists_isCycleCrosscut {H F : Graph α β} {e : β} {u v : α} {D : List β}
    (hcyc : H.IsCycleThrough e u v D) (hFH : F ≤ H) {S₁ S₂ : Set α}
    (hdisj : Disjoint S₁ S₂) (hcover : H.walkVertices u D = S₁ ∪ S₂)
    (hpres : ∀ f ∈ e :: D, f ∈ E(F) → ∀ z w, H.IsLink f z w → (z ∈ S₁ ↔ w ∈ S₁))
    (hconn : F.Connected) (ha : ∃ a ∈ S₁, a ∈ V(F)) (hb : ∃ b ∈ S₂, b ∈ V(F)) :
    ∃ (a b : α) (R D₁ D₂ : List β), IsCycleCrosscut H F e u v D a b R D₁ D₂ := by
  classical
  have hside : ∀ (a' b' : α) (T : List β), H.IsWalk a' T b' → (∀ f ∈ T, f ∈ E(F)) →
      (∀ f ∈ T, f ∈ e :: D) → a' ∈ S₁ → b' ∈ S₁ := by
    intro a' b' T hw
    induction hw with
    | nil => exact fun _ _ hm => hm
    | @cons z w b' f T hl hW ih =>
      intro hFe hCe hz
      exact ih (fun f' hf' => hFe f' (List.mem_cons_of_mem _ hf'))
        (fun f' hf' => hCe f' (List.mem_cons_of_mem _ hf'))
        ((hpres f (hCe f List.mem_cons_self) (hFe f List.mem_cons_self) z w hl).1 hz)
  obtain ⟨a₀, ha₀S, ha₀F⟩ := ha
  obtain ⟨b₀, hb₀S, hb₀F⟩ := hb
  have hex : ∃ k, ∃ (T : List β) (a b : α),
      T.length = k ∧ F.IsWalk a T b ∧ a ∈ S₁ ∧ b ∈ S₂ := by
    obtain ⟨T, hT⟩ := hconn.reaches ha₀F hb₀F
    exact ⟨T.length, T, a₀, b₀, rfl, hT, ha₀S, hb₀S⟩
  obtain ⟨T, a, b, hTlen, hTwalk, haS, hbS⟩ := Nat.find_spec hex
  have hmin : ∀ (T' : List β) (a' b' : α), F.IsWalk a' T' b' → a' ∈ S₁ → b' ∈ S₂ →
      T.length ≤ T'.length := by
    intro T' a' b' hw' h1 h2
    rw [hTlen]
    exact Nat.find_le ⟨T', a', b', rfl, hw', h1, h2⟩
  have hR : F.IsPath a T b := hTwalk.isPath_of_minLength fun W' hW' => hmin W' a b hW' haS hbS
  have hTedges : ∀ f ∈ T, f ∈ E(F) := fun f hf => hR.edge_mem hf
  have hab : a ≠ b := by
    rintro rfl
    exact Set.disjoint_left.1 hdisj haS hbS
  have haC : a ∈ H.walkVertices u D := by rw [hcover]; exact Or.inl haS
  have hbC : b ∈ H.walkVertices u D := by rw [hcover]; exact Or.inr hbS
  obtain ⟨D₁, D₂, harc₁, harc₂, hsplit, -⟩ := hcyc.split_at haC hbC hab
  have hTvert : H.walkVertices a T = F.walkVertices a T := walkVertices_congr_of_le hFH hTedges
  have hinterior : ∀ y ∈ H.walkVertices a T, y ≠ a → y ≠ b → y ∉ H.walkVertices u D := by
    intro y hy hya hyb hyC
    rw [hTvert] at hy
    obtain ⟨T₁, T₂, hTcat, hT₁, hT₂, -⟩ := hR.split hy
    have hlen₁ : 1 ≤ T₁.length := by
      cases T₁ with
      | nil => exact absurd hT₁.isWalk.eq_of_nil.symm hya
      | cons _ _ => simp
    have hlen₂ : 1 ≤ T₂.length := by
      cases T₂ with
      | nil => exact absurd hT₂.isWalk.eq_of_nil hyb
      | cons _ _ => simp
    have hcat : T.length = T₁.length + T₂.length := by rw [hTcat, List.length_append]
    rw [hcover] at hyC
    rcases hyC with hy₁ | hy₂
    · have := hmin T₂ y b hT₂.isWalk hy₁ hbS
      omega
    · have := hmin T₁ a y hT₁.isWalk haS hy₂
      omega
  have hedges_new : ∀ f ∈ T, f ∉ D ++ [e] := by
    intro f hf hfC
    have hfC' : f ∈ e :: D := by
      simp only [List.mem_append, List.mem_cons] at hfC ⊢
      tauto
    have hfF : f ∈ E(F) := hTedges f hf
    obtain ⟨z, w, hlfF⟩ := exists_isLink_of_mem_edgeSet hfF
    have hlf : H.IsLink f z w := hlfF.mono hFH
    have hz' : z = a ∨ z = b := by
      by_contra hcon
      push Not at hcon
      exact hinterior z (mem_walkVertices_of_mem_covered ⟨f, hf, hlf.inc_left⟩) hcon.1 hcon.2
        (hcyc.mem_walkVertices_of_inc hfC' hlf.inc_left)
    have hw' : w = a ∨ w = b := by
      by_contra hcon
      push Not at hcon
      exact hinterior w (mem_walkVertices_of_mem_covered ⟨f, hf, hlf.inc_right⟩) hcon.1 hcon.2
        (hcyc.mem_walkVertices_of_inc hfC' hlf.inc_right)
    have hzw : z ≠ w := by
      rintro rfl
      exact hR.not_isLoopAt hf z hlfF
    have hlink : H.IsLink f a b := by
      rcases hz' with rfl | rfl
      · rcases hw' with rfl | rfl
        · exact absurd rfl hzw
        · exact hlf
      · rcases hw' with rfl | rfl
        · exact hlf.symm
        · exact absurd rfl hzw
    refine Set.disjoint_left.1 hdisj (hside a b [f] (IsWalk.single hlink) ?_ ?_ haS) hbS
    · intro f' hf'
      rw [List.mem_singleton.1 hf']
      exact hfF
    · intro f' hf'
      rw [List.mem_singleton.1 hf']
      exact hfC'
  have houtside : ∀ (T' : List β), H.IsWalk a T' b → (∀ f ∈ T', f ∈ e :: D) →
      ∃ f ∈ T', f ∉ E(F) := by
    intro T' hw hC
    by_contra hcon
    push Not at hcon
    exact Set.disjoint_left.1 hdisj (hside a b T' hw hcon hC haS) hbS
  have hD₁C : ∀ f ∈ D₁, f ∈ e :: D :=
    fun f hf => hsplit.mem_iff.1 (List.mem_append_left _ hf)
  have hD₂C : ∀ f ∈ D₂, f ∈ e :: D :=
    fun f hf => hsplit.mem_iff.1 (List.mem_append_right _ hf)
  obtain ⟨f₂, hf₂, hf₂F⟩ := houtside D₂.reverse harc₂.reverse.isWalk
    fun f hf => hD₂C f (List.mem_reverse.1 hf)
  exact ⟨a, b, T, D₁, D₂,
    { ne := hab
      arc₁ := harc₁
      arc₂ := harc₂
      split := hsplit
      isPath := hR.mono hFH
      mem_left := haC
      mem_right := hbC
      edges_mem := hTedges
      edges_new := hedges_new
      interior := hinterior
      outside₁ := houtside D₁ harc₁.isWalk hD₁C
      outside₂ := ⟨f₂, List.mem_reverse.1 hf₂, hf₂F⟩ }⟩
end General
section Chain
variable {β : Type*} {Γ : ℕ → Graph Plane β} {G : Graph Plane β} {drawing : β → ℝ → Plane}
variable {n : ℕ}
theorem IsPlaneChain.crosscutExists (h : IsPlaneChain Γ drawing G n) {x : Plane} :
    CrosscutExists Γ drawing n x := by
  intro i m him e u v D hcyc _hin hA hB
  obtain ⟨gA, hgAC, hgAJ, hgAF⟩ := hA
  obtain ⟨gB, hgBC, hgBL, hgBF⟩ := hB
  have hFH : Γ (i + m + 1) ≤ chainUnion Γ i (m + 2) := h.le_block him (by omega) (by omega)
  have hJH : Γ (i + m + 2) ≤ chainUnion Γ i (m + 2) := h.le_block him (by omega) (by omega)
  have hLH : chainUnion Γ i m ≤ chainUnion Γ i (m + 2) :=
    chainUnion_le fun p hp _ => h.le_block him hp (by omega)
  have hsplit : ∀ f ∈ E(chainUnion Γ i (m + 2)),
      f ∈ E(chainUnion Γ i m) ∨ f ∈ E(Γ (i + m + 1)) ∨ f ∈ E(Γ (i + m + 2)) := by
    intro f hf
    obtain ⟨p, hp, hp', hfp⟩ := mem_edgeSet_chainUnion.1 hf
    rcases Nat.lt_or_ge p (i + m + 1) with hlt | hge
    · exact Or.inl (mem_edgeSet_chainUnion.2 ⟨p, hp, by omega, hfp⟩)
    rcases Nat.lt_or_ge p (i + m + 2) with hlt' | hge'
    · obtain rfl : p = i + m + 1 := by omega
      exact Or.inr (Or.inl hfp)
    · obtain rfl : p = i + m + 2 := by omega
      exact Or.inr (Or.inr hfp)
  have hVdisj : ∀ z : Plane, z ∈ V(chainUnion Γ i m) → z ∈ V(Γ (i + m + 2)) → False := by
    intro z hz hz'
    exact Set.disjoint_left.1 (h.disjoint_block_far (by omega))
      (vertexSet_subset_pointSet hz) (vertexSet_subset_pointSet hz')
  have hgAB : gA ≠ gB := by
    rintro rfl
    obtain ⟨p, hp, hp', hgp⟩ := mem_edgeSet_chainUnion.1 hgBL
    exact Set.disjoint_left.1
      (h.disjoint_edgeSet (p := p) (q := i + m + 2) (by omega) (by omega) (by omega)) hgp hgAJ
  obtain ⟨p₀, p₁, q₀, q₁, W₁, W₂, hlA, hW₁, hlB, hW₂, hperm, hdisj, hcover⟩ :=
    hcyc.split_at_edges hgAC hgBC hgAB
  have hlAJ : (Γ (i + m + 2)).IsLink gA p₁ p₀ := (hJH.isLink_iff hgAJ).2 hlA
  have hlBL : (chainUnion Γ i m).IsLink gB q₀ q₁ := (hLH.isLink_iff hgBL).2 hlB
  have hpres : ∀ f ∈ e :: D, f ∈ E(Γ (i + m + 1)) → ∀ z w : Plane,
      (chainUnion Γ i (m + 2)).IsLink f z w →
      (z ∈ (chainUnion Γ i (m + 2)).walkVertices p₀ W₁ ↔
        w ∈ (chainUnion Γ i (m + 2)).walkVertices p₀ W₁) := by
    intro f hfC hfF z w hlf
    have hfA : f ≠ gA := fun hh => hgAF (hh ▸ hfF)
    have hfB : f ≠ gB := fun hh => hgBF (hh ▸ hfF)
    have hfW : f ∈ W₁ ∨ f ∈ W₂ := by
      rcases List.mem_cons.1 (hperm.mem_iff.2 hfC) with rfl | hmem
      · exact absurd rfl hfA
      rcases List.mem_append.1 hmem with hmem' | hmem'
      · exact Or.inl hmem'
      rcases List.mem_cons.1 hmem' with rfl | hmem''
      · exact absurd rfl hfB
      · exact Or.inr hmem''
    rcases hfW with hfW | hfW
    · exact iff_of_true (mem_walkVertices_of_mem_covered ⟨f, hfW, hlf.inc_left⟩)
        (mem_walkVertices_of_mem_covered ⟨f, hfW, hlf.inc_right⟩)
    · refine iff_of_false (fun hz => ?_) fun hw => ?_
      · exact Set.disjoint_left.1 hdisj hz
          (mem_walkVertices_of_mem_covered ⟨f, hfW, hlf.inc_left⟩)
      · exact Set.disjoint_left.1 hdisj hw
          (mem_walkVertices_of_mem_covered ⟨f, hfW, hlf.inc_right⟩)
  have hclaimA : ∃ a ∈ (chainUnion Γ i (m + 2)).walkVertices p₀ W₁, a ∈ V(Γ (i + m + 1)) := by
    have hwalk : (chainUnion Γ i (m + 2)).IsWalk p₁ (gA :: (W₁ ++ [gB])) q₁ :=
      .cons hlA (hW₁.isWalk.append (IsWalk.single hlB))
    obtain ⟨f, hf, z, w, hlf, hzJ, hwJ⟩ := hwalk.crossing (S := V(Γ (i + m + 2)))
      hlAJ.left_mem fun hh => hVdisj q₁ hlBL.right_mem hh
    have hfJ : f ∉ E(Γ (i + m + 2)) := fun hh => hwJ ((hJH.isLink_iff hh).2 hlf).right_mem
    have hfL : f ∉ E(chainUnion Γ i m) := fun hh =>
      hVdisj z ((hLH.isLink_iff hh).2 hlf).left_mem hzJ
    have hfF : f ∈ E(Γ (i + m + 1)) := by
      rcases hsplit f hlf.edge_mem with hh | hh | hh
      · exact absurd hh hfL
      · exact hh
      · exact absurd hh hfJ
    have hfW₁ : f ∈ W₁ := by
      rcases List.mem_cons.1 hf with rfl | hf'
      · exact absurd hfF hgAF
      rcases List.mem_append.1 hf' with hf'' | hf''
      · exact hf''
      · obtain rfl : f = gB := by simpa using hf''
        exact absurd hfF hgBF
    exact ⟨z, mem_walkVertices_of_mem_covered ⟨f, hfW₁, hlf.inc_left⟩,
      ((hFH.isLink_iff hfF).2 hlf).left_mem⟩
  have hclaimB : ∃ b ∈ (chainUnion Γ i (m + 2)).walkVertices q₁ W₂, b ∈ V(Γ (i + m + 1)) := by
    have hwalk : (chainUnion Γ i (m + 2)).IsWalk q₁ (W₂ ++ [gA]) p₀ :=
      hW₂.isWalk.append (IsWalk.single hlA)
    obtain ⟨f, hf, z, w, hlf, hzL, hwL⟩ := hwalk.crossing (S := V(chainUnion Γ i m))
      hlBL.right_mem fun hh => hVdisj p₀ hh hlAJ.right_mem
    have hfL : f ∉ E(chainUnion Γ i m) := fun hh => hwL ((hLH.isLink_iff hh).2 hlf).right_mem
    have hfJ : f ∉ E(Γ (i + m + 2)) := fun hh =>
      hVdisj z hzL ((hJH.isLink_iff hh).2 hlf).left_mem
    have hfF : f ∈ E(Γ (i + m + 1)) := by
      rcases hsplit f hlf.edge_mem with hh | hh | hh
      · exact absurd hh hfL
      · exact hh
      · exact absurd hh hfJ
    have hfW₂ : f ∈ W₂ := by
      rcases List.mem_append.1 hf with hf' | hf'
      · exact hf'
      · obtain rfl : f = gA := by simpa using hf'
        exact absurd hfF hgAF
    exact ⟨z, mem_walkVertices_of_mem_covered ⟨f, hfW₂, hlf.inc_left⟩,
      ((hFH.isLink_iff hfF).2 hlf).left_mem⟩
  exact exists_isCycleCrosscut hcyc hFH hdisj hcover hpres
    (h.twoConnected _ (by omega)).connected hclaimA hclaimB
end Chain
end Graph
end


-- === MOD: Schoenflies.OuterChainClosed ===
section
open Set Schoenflies
open scoped Graph
namespace Graph
variable {β : Type*} {Γ : ℕ → Graph Plane β} {G : Graph Plane β} {drawing : β → ℝ → Plane}
  {n : ℕ} {x : Plane}
namespace IsPlaneChain
theorem outer_chain' (h : IsPlaneChain Γ drawing G n) (hout : OuterOnPairs Γ drawing n x) :
    x ∈ exterior (chainUnion Γ 0 n) drawing ∧
      ¬ Bornology.IsBounded (face (chainUnion Γ 0 n) drawing x) :=
  h.outer_chain_of_crosscutExists hout h.crosscutExists
end IsPlaneChain
end Graph
end


-- === MOD: Schoenflies.ArcComplement ===
section
open Metric Set unitInterval
open scoped Graph
namespace Schoenflies
public def segGraph (S : Set Piece) : Graph Plane Piece where
  vertexSet := {v | ∃ P ∈ S, v = P.1 ∨ v = P.2}
  IsLink P x y := P ∈ S ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1))
  edgeSet := S
  isLink_symm := fun _ _ => ⟨fun _ _ h => ⟨h.1, by tauto⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro P x y v w ⟨-, hxy⟩ ⟨-, hvw⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro P
    exact ⟨fun hP => ⟨P.1, P.2, hP, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hP, _⟩ => hP⟩
  left_mem_of_isLink := by
    rintro P x y ⟨hP, h⟩
    exact ⟨P, hP, by tauto⟩
variable {S T : Set Piece} {P : Piece} {x y v : Plane}
@[simp] theorem segGraph_vertexSet (S : Set Piece) :
    V(segGraph S) = {v | ∃ P ∈ S, v = P.1 ∨ v = P.2} := rfl
@[simp] theorem segGraph_edgeSet (S : Set Piece) : E(segGraph S) = S := rfl
@[simp] theorem segGraph_isLink :
    (segGraph S).IsLink P x y ↔ P ∈ S ∧ ((x = P.1 ∧ y = P.2) ∨ (x = P.2 ∧ y = P.1)) := Iff.rfl
theorem mem_vertexSet_segGraph : v ∈ V(segGraph S) ↔ ∃ P ∈ S, v = P.1 ∨ v = P.2 := Iff.rfl
theorem mem_vertexSet_segGraph_of_end (hP : P ∈ S) (h : v = P.1 ∨ v = P.2) :
    v ∈ V(segGraph S) := ⟨P, hP, h⟩
theorem segGraph_mono (h : S ⊆ T) : segGraph S ≤ segGraph T where
  vertexSet_mono := by rintro v ⟨P, hP, hv⟩; exact ⟨P, h hP, hv⟩
  isLink_mono := by rintro P a b ⟨hP, hab⟩; exact ⟨h hP, hab⟩
theorem segGraph_finite (hS : S.Finite) : Graph.Finite (segGraph S) where
  finite_vertexSet := by
    refine Set.Finite.subset ((hS.image (fun P : Piece => P.1)).union
      (hS.image (fun P : Piece => P.2))) ?_
    rintro v ⟨P, hP, rfl | rfl⟩
    exacts [Or.inl ⟨P, hP, rfl⟩, Or.inr ⟨P, hP, rfl⟩]
  finite_edgeSet := hS
theorem overlayGraph_eq_segGraph (pieces : List Piece) (points : List Plane) :
    overlayGraph pieces points = segGraph {Q | Q ∈ overlayPieces pieces points} := rfl
theorem pointSet_segGraph (S : Set Piece) :
    Graph.pointSet (segGraph S) segmentDrawing = ⋃ P ∈ S, P.seg := by
  ext z
  simp only [Graph.pointSet, mem_union, mem_iUnion, exists_prop, segGraph_vertexSet,
    mem_setOf_eq, segGraph_edgeSet, edgeArc_segmentDrawing]
  constructor
  · rintro (⟨P, hP, hzP⟩ | ⟨P, hP, hzP⟩)
    · refine ⟨P, hP, ?_⟩
      rcases hzP with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    · exact ⟨P, hP, hzP⟩
  · rintro ⟨P, hP, hzP⟩
    exact Or.inr ⟨P, hP, hzP⟩
theorem exists_overlayPiece_mem_subset {pieces : List Piece} {points : List Plane}
    {x : Plane} {P₀ : Piece} (hP₀ : P₀ ∈ pieces) (hx : x ∈ P₀.seg) :
    ∃ Q ∈ overlayPieces pieces points, x ∈ Q.seg ∧ Q.seg ⊆ P₀.seg := by
  have hcov : x ∈ cover (subdivide [P₀] points) := by
    rw [subdivide_cover, cover_cons, cover_nil, union_empty]
    exact hx
  simp only [cover, mem_iUnion, exists_prop] at hcov
  obtain ⟨Q, hQ, hxQ⟩ := hcov
  have hQpieces : Q ∈ subdivide pieces points :=
    subdivide_mono points (by simpa using hP₀) Q hQ
  have hQsub : Q.seg ⊆ P₀.seg := by
    obtain ⟨R, hR, hseg, -⟩ := subdivide_subset [P₀] points Q hQ
    rw [List.mem_singleton] at hR
    exact hR ▸ hseg
  exact ⟨orientPiece Q, mem_overlayPieces.2 ⟨Q, hQpieces, rfl⟩, by rwa [orientPiece_seg],
    by rw [orientPiece_seg]; exact hQsub⟩
variable {pieces : List Piece} {points : List Plane} {c c₁ c₂ : Plane} {r : ℝ}
public def squareEdges (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) : Set Piece :=
  {Q | Q ∈ overlayPieces pieces points ∧ Q.seg ⊆ frontier (Plane.closedSquare c r)}
public def squareGraph (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) :
    Graph Plane Piece :=
  segGraph (squareEdges pieces points c r)
theorem squareEdges_finite : (squareEdges pieces points c r).Finite :=
  (overlayPieces pieces points).finite_toSet.subset fun _ hQ => hQ.1
theorem squareGraph_le : squareGraph pieces points c r ≤ overlayGraph pieces points :=
  segGraph_mono fun _ hQ => hQ.1
public instance squareGraph_finite : Graph.Finite (squareGraph pieces points c r) :=
  segGraph_finite squareEdges_finite
theorem pointSet_squareGraph_subset :
    Graph.pointSet (squareGraph pieces points c r) segmentDrawing ⊆
      frontier (Plane.closedSquare c r) := by
  rw [squareGraph, pointSet_segGraph]
  exact iUnion₂_subset fun _ hQ => hQ.2
theorem pointSet_squareGraph (hr : 0 ≤ r) (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    Graph.pointSet (squareGraph pieces points c r) segmentDrawing =
      frontier (Plane.closedSquare c r) := by
  refine subset_antisymm pointSet_squareGraph_subset fun z hz => ?_
  rw [← cover_squarePieces c hr] at hz
  simp only [cover, mem_iUnion, exists_prop] at hz
  obtain ⟨P₀, hP₀, hzP₀⟩ := hz
  obtain ⟨Q, hQ, hzQ, hQsub⟩ := exists_overlayPiece_mem_subset (points := points) (hsub P₀ hP₀) hzP₀
  have hQfr : Q.seg ⊆ frontier (Plane.closedSquare c r) := by
    rw [← cover_squarePieces c hr]
    exact hQsub.trans fun w hw => mem_iUnion₂.2 ⟨P₀, hP₀, hw⟩
  rw [squareGraph, pointSet_segGraph]
  exact mem_iUnion₂.2 ⟨Q, ⟨hQ, hQfr⟩, hzQ⟩
theorem mem_vertexSet_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg) (hr : 0 ≤ r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {z : Plane} (hz : z ∈ points)
    (hzf : z ∈ frontier (Plane.closedSquare c r)) :
    z ∈ V(squareGraph pieces points c r) := by
  rw [← cover_squarePieces c hr] at hzf
  simp only [cover, mem_iUnion, exists_prop] at hzf
  obtain ⟨P₀, hP₀, hzP₀⟩ := hzf
  obtain ⟨Q, hQ, hend, hQsub⟩ :=
    exists_overlayPiece_end_subset (points := points) hnd hz (hsub P₀ hP₀) hzP₀
  have hQfr : Q.seg ⊆ frontier (Plane.closedSquare c r) := by
    rw [← cover_squarePieces c hr]
    exact hQsub.trans fun w hw => mem_iUnion₂.2 ⟨P₀, hP₀, hw⟩
  exact mem_vertexSet_segGraph_of_end ⟨hQ, hQfr⟩ hend
theorem exists_two_vertices_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r) (hd : Plane.supDist c₁ c₂ < r)
    (h₁ : ∀ P ∈ squarePieces c₁ r, P ∈ pieces) (h₂ : ∀ P ∈ squarePieces c₂ r, P ∈ pieces) :
    ∃ a b : Plane, a ≠ b ∧
      a ∈ V(squareGraph pieces points c₁ r) ∧ a ∈ V(squareGraph pieces points c₂ r) ∧
      b ∈ V(squareGraph pieces points c₁ r) ∧ b ∈ V(squareGraph pieces points c₂ r) := by
  obtain ⟨a, b, hab, ha, hb, haf, hbf⟩ :=
    exists_two_cut_points (points := points) hnd hMeets hr hd h₁ h₂
  exact ⟨a, b, hab,
    mem_vertexSet_squareGraph hnd hr.le h₁ ha haf.1,
    mem_vertexSet_squareGraph hnd hr.le h₂ ha haf.2,
    mem_vertexSet_squareGraph hnd hr.le h₁ hb hbf.1,
    mem_vertexSet_squareGraph hnd hr.le h₂ hb hbf.2⟩
public noncomputable def familyPieces (c : ℕ → Plane) (N : ℕ) (r : ℝ) : List Piece :=
  (List.range (N + 1)).flatMap fun j => squarePieces (c j) r
variable {c : ℕ → Plane} {N m i j : ℕ}
theorem mem_familyPieces {P : Piece} :
    P ∈ familyPieces c N r ↔ ∃ j ≤ N, P ∈ squarePieces (c j) r := by
  simp only [familyPieces, List.mem_flatMap, List.mem_range]
  exact ⟨fun ⟨j, hj, hP⟩ => ⟨j, by omega, hP⟩, fun ⟨j, hj, hP⟩ => ⟨j, by omega, hP⟩⟩
theorem squarePieces_subset_familyPieces (hj : j ≤ N) :
    ∀ P ∈ squarePieces (c j) r, P ∈ familyPieces c N r :=
  fun _ hP => mem_familyPieces.2 ⟨j, hj, hP⟩
theorem familyPieces_nondeg (hr : 0 < r) : ∀ P ∈ familyPieces c N r, P.Nondeg := by
  intro P hP
  obtain ⟨j, -, hPj⟩ := mem_familyPieces.1 hP
  exact squarePieces_nondeg (c j) hr P hPj
public noncomputable def familyPoints (c : ℕ → Plane) (N : ℕ) (r : ℝ) : List Plane :=
  (exists_cut_points (familyPieces c N r)).choose
theorem familyPoints_endsAreCut : EndsAreCut (familyPieces c N r) (familyPoints c N r) :=
  (exists_cut_points (familyPieces c N r)).choose_spec.1
theorem familyPoints_meetsAreCut : MeetsAreCut (familyPieces c N r) (familyPoints c N r) :=
  (exists_cut_points (familyPieces c N r)).choose_spec.2
public noncomputable def familyOverlay (c : ℕ → Plane) (N : ℕ) (r : ℝ) : Graph Plane Piece :=
  overlayGraph (familyPieces c N r) (familyPoints c N r)
public noncomputable def familySquare (c : ℕ → Plane) (N : ℕ) (r : ℝ) (j : ℕ) : Graph Plane Piece :=
  squareGraph (familyPieces c N r) (familyPoints c N r) (c j) r
public noncomputable def familyChain (c : ℕ → Plane) (N m : ℕ) (r : ℝ) (i : ℕ) : Graph Plane Piece :=
  Graph.chainUnion (familySquare c N r) (i * m) m
theorem familySquare_le : familySquare c N r j ≤ familyOverlay c N r := squareGraph_le
public instance familySquare_finite : Graph.Finite (familySquare c N r j) := squareGraph_finite
theorem familyChain_le : familyChain c N m r i ≤ familyOverlay c N r :=
  Graph.chainUnion_le fun _ _ _ => familySquare_le
theorem familyChain_finite : (familyChain c N m r i).Finite :=
  Graph.chainUnion_finite fun _ _ _ => familySquare_finite
theorem familyOverlay_isDrawing (hr : 0 < r) :
    Graph.IsDrawing (familyOverlay c N r) segmentDrawing :=
  overlayGraph_isDrawing _ _ (familyPieces_nondeg hr) familyPoints_endsAreCut
    familyPoints_meetsAreCut
theorem pointSet_familySquare (hr : 0 < r) (hj : j ≤ N) :
    Graph.pointSet (familySquare c N r j) segmentDrawing =
      frontier (Plane.closedSquare (c j) r) :=
  pointSet_squareGraph hr.le (squarePieces_subset_familyPieces hj)
theorem exists_mem_frontier_of_mem_pointSet_familyChain {z : Plane}
    (hz : z ∈ Graph.pointSet (familyChain c N m r i) segmentDrawing) :
    ∃ j, i * m ≤ j ∧ j ≤ i * m + m ∧ z ∈ frontier (Plane.closedSquare (c j) r) := by
  obtain ⟨p, hp, hp', hzp⟩ := Graph.IsPlaneChain.mem_pointSet_block hz
  exact ⟨p, hp, hp', pointSet_squareGraph_subset hzp⟩
public def SquaresTwoConnected : Prop :=
  ∀ (pieces : List Piece) (points : List Plane), (∀ P ∈ pieces, P.Nondeg) →
    EndsAreCut pieces points → MeetsAreCut pieces points →
    ∀ (c : Plane) (r : ℝ), 0 < r → (∀ P ∈ squarePieces c r, P ∈ pieces) →
      (squareGraph pieces points c r).IsTwoConnected
theorem familySquare_isTwoConnected (h2c : SquaresTwoConnected) (hr : 0 < r) (hj : j ≤ N) :
    (familySquare c N r j).IsTwoConnected :=
  h2c _ _ (familyPieces_nondeg hr) familyPoints_endsAreCut familyPoints_meetsAreCut _ r hr
    (squarePieces_subset_familyPieces hj)
theorem exists_two_vertices_familySquare (hr : 0 < r) {j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N)
    (hd : Plane.supDist (c j) (c j') < r) :
    ∃ a b : Plane, a ≠ b ∧ a ∈ V(familySquare c N r j) ∧ a ∈ V(familySquare c N r j') ∧
      b ∈ V(familySquare c N r j) ∧ b ∈ V(familySquare c N r j') :=
  exists_two_vertices_squareGraph (familyPieces_nondeg hr) familyPoints_meetsAreCut hr hd
    (squarePieces_subset_familyPieces hj) (squarePieces_subset_familyPieces hj')
theorem familyChain_isTwoConnected (h2c : SquaresTwoConnected) (hr : 0 < r)
    (hi : i * m + m ≤ N) (hstep : ∀ q < N, Plane.supDist (c q) (c (q + 1)) < r) :
    (familyChain c N m r i).IsTwoConnected :=
  Graph.chainUnion_isTwoConnected (G := familyOverlay c N r)
    (fun _ _ _ => familySquare_le)
    (fun q _ hq' => familySquare_isTwoConnected h2c hr (by omega))
    fun q _ hq' => exists_two_vertices_familySquare hr (by omega) (by omega)
      (hstep q (by omega))
theorem isPlaneChain_familyChain {n : ℕ} (h2c : SquaresTwoConnected) (hr : 0 < r)
    (hn : 2 ≤ n) (hN : n * m + m ≤ N)
    (hstep : ∀ q < N, Plane.supDist (c q) (c (q + 1)) < r)
    (hfar : ∀ p q, p ≤ n → q ≤ n → p + 1 < q →
      ∀ j, p * m ≤ j → j ≤ p * m + m → ∀ j', q * m ≤ j' → j' ≤ q * m + m →
        2 * r < Plane.supDist (c j) (c j')) :
    Graph.IsPlaneChain (familyChain c N m r) segmentDrawing (familyOverlay c N r) n := by
  have hblock : ∀ p ≤ n, p * m + m ≤ N := by
    intro p hp
    have : p * m ≤ n * m := Nat.mul_le_mul_right _ hp
    omega
  refine ⟨hn, fun _ _ => familyChain_le, familyOverlay_isDrawing hr, ?_,
    fun _ _ => familyChain_finite, ?_, ?_, ?_⟩
  ·
    intro g _
    rw [edgeArc_segmentDrawing]
    exact isPolygonal_segment g.1 g.2
  · exact fun p hp => familyChain_isTwoConnected h2c hr (hblock p hp) hstep
  ·
    intro p hp
    have hpm : (p + 1) * m = p * m + m := by ring
    have hjN : p * m + m ≤ N := hblock p (by omega)
    obtain ⟨a, b, hab, ha, -, hb, -⟩ :=
      exists_two_vertices_familySquare (c := c) hr hjN hjN
        (by rw [Plane.supDist_self]; exact hr)
    have hle₁ : familySquare c N r (p * m + m) ≤ familyChain c N m r p :=
      Graph.le_chainUnion (G := familyOverlay c N r) (fun _ _ _ => familySquare_le)
        (by omega) (by omega)
    have hle₂ : familySquare c N r (p * m + m) ≤ familyChain c N m r (p + 1) :=
      Graph.le_chainUnion (G := familyOverlay c N r) (fun _ _ _ => familySquare_le)
        (by omega) (by omega)
    exact ⟨a, b, hab, hle₁.vertexSet_mono ha, hle₂.vertexSet_mono ha,
      hle₁.vertexSet_mono hb, hle₂.vertexSet_mono hb⟩
  ·
    intro p q hp hq hpq
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨j, hj, hj', hzj⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hz
    obtain ⟨k, hk, hk', hzk⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hz'
    rw [Plane.frontier_closedSquare, mem_setOf_eq] at hzj hzk
    have htri := Plane.supDist_triangle (c j) z (c k)
    rw [Plane.supDist_comm (c j) z] at htri
    exact absurd (hfar p q hp hq hpq j hj hj' k hk hk') (by rw [hzj, hzk] at htri; linarith)
theorem outer_of_notMem_closedSquare {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    {c₀ : Plane} {R : ℝ} (hsub : Graph.pointSet G drawing ⊆ Plane.closedSquare c₀ R)
    {base : Plane} (hbase : base ∉ Plane.closedSquare c₀ R) :
    base ∈ Graph.exterior G drawing ∧ ¬ Bornology.IsBounded (Graph.face G drawing base) := by
  refine ⟨fun h => hbase (hsub h), fun hb => ?_⟩
  have hsub' : (Plane.closedSquare c₀ R)ᶜ ⊆ Graph.face G drawing base :=
    (Plane.isConnected_compl_closedSquare c₀ R).isPreconnected.subset_connectedComponentIn
      hbase (compl_subset_compl.2 hsub)
  exact Plane.not_isBounded_compl_closedSquare c₀ R (hb.subset hsub')
theorem connectedComponentIn_compl_frontier_closedSquare {c₀ : Plane} {R : ℝ} {z : Plane}
    (hz : z ∈ Plane.openSquare c₀ R) :
    connectedComponentIn (frontier (Plane.closedSquare c₀ R))ᶜ z = Plane.openSquare c₀ R :=
  Plane.connectedComponentIn_eq_of_frontier_disjoint (Plane.isOpen_openSquare c₀ R)
    (Plane.convex_openSquare c₀ R).isPreconnected
    (by rw [Plane.compl_frontier_closedSquare]; exact subset_union_left)
    (by
      rw [eq_empty_iff_forall_notMem]
      exact fun w hw => hw.2 (Plane.frontier_openSquare_subset c₀ R hw.1))
    hz
theorem notMem_face_of_mem_openSquare {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    {c₀ : Plane} {R : ℝ} (hfr : frontier (Plane.closedSquare c₀ R) ⊆ Graph.pointSet G drawing)
    {base z : Plane} (hb : ¬ Bornology.IsBounded (Graph.face G drawing base))
    (hz : z ∈ Plane.openSquare c₀ R) : z ∉ Graph.face G drawing base := by
  intro hmem
  have hsub : Graph.face G drawing base ⊆ (frontier (Plane.closedSquare c₀ R))ᶜ :=
    fun w hw hw' => Graph.face_subset_exterior _ _ _ hw (hfr hw')
  have hcomp : Graph.face G drawing base ⊆
      connectedComponentIn (frontier (Plane.closedSquare c₀ R))ᶜ z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hmem hsub
  rw [connectedComponentIn_compl_frontier_closedSquare hz] at hcomp
  exact hb ((Plane.isBounded_closedSquare c₀ R).subset
    (hcomp.trans fun w hw => show Plane.supDist w c₀ ≤ R from le_of_lt hw))
theorem outerOnPairs_familyChain {n : ℕ} {R : ℝ} {x : Plane}
    (hcontain : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) + r ≤ R)
    (hx : ∀ p, p + 1 ≤ n → R < Plane.supDist x (c (p * m))) :
    Graph.OuterOnPairs (familyChain c N m r) segmentDrawing n x := by
  intro p hp
  refine outer_of_notMem_closedSquare (c₀ := c (p * m)) (R := R) ?_ ?_
  ·
    intro z hz
    rw [Graph.chainUnion_one, Graph.pointSet_union] at hz
    have key : ∀ i, p ≤ i → i ≤ p + 1 →
        z ∈ Graph.pointSet (familyChain c N m r i) segmentDrawing →
        z ∈ Plane.closedSquare (c (p * m)) R := by
      intro i hi hi' hzi
      obtain ⟨j, hj, hj', hzj⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hzi
      rw [Plane.frontier_closedSquare, mem_setOf_eq] at hzj
      have hjlo : p * m ≤ j := le_trans (Nat.mul_le_mul_right _ hi) hj
      have hjhi : j ≤ p * m + m + m := by
        have : i * m ≤ (p + 1) * m := Nat.mul_le_mul_right _ hi'
        have hpm : (p + 1) * m = p * m + m := by ring
        omega
      have htri := Plane.supDist_triangle z (c j) (c (p * m))
      have := hcontain p hp j hjlo hjhi
      exact show Plane.supDist z (c (p * m)) ≤ R by rw [hzj] at htri; linarith
    rcases hz with hz | hz
    · exact key p le_rfl (by omega) hz
    · exact key (p + 1) (by omega) le_rfl hz
  · exact fun hmem => absurd (hx p hp) (not_lt.2 hmem)
theorem outer_face_familyChain {n : ℕ} {x : Plane}
    (hchain : Graph.IsPlaneChain (familyChain c N m r) segmentDrawing (familyOverlay c N r) n)
    (hout : Graph.OuterOnPairs (familyChain c N m r) segmentDrawing n x) :
    x ∈ Graph.exterior (Graph.chainUnion (familyChain c N m r) 0 n) segmentDrawing ∧
      ¬ Bornology.IsBounded
        (Graph.face (Graph.chainUnion (familyChain c N m r) 0 n) segmentDrawing x) :=
  hchain.outer_chain' hout
theorem lt_supDist_of_le_dist {x y : Plane} {t : ℝ} (ht : 0 < t) (h : t ≤ dist x y) :
    t / 2 < Plane.supDist x y := by
  have h2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hle : dist x y ≤ Real.sqrt 2 * Plane.supDist x y := by
    rw [dist_eq_norm]
    exact Plane.norm_le_sqrt_two_mul_supNorm _
  have hsd : 0 < Plane.supDist x y := by nlinarith
  nlinarith
theorem sample_mem_Icc_of_block {K m j p : ℕ} (hm : 0 < m) (h₁ : p * m ≤ j)
    (h₂ : j ≤ (p + 1) * m) : sample (K * m) j ∈ Icc (sample K p) (sample K (p + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [← sample_mul (k := K) (i := p) hm]; exact sample_mono h₁
  · rw [← sample_mul (k := K) (i := p + 1) hm]; exact sample_mono h₂
theorem exists_block_index {j m n : ℕ} (hj : j ≤ (n + 1) * m) :
    ∃ i ≤ n, i * m ≤ j ∧ j ≤ i * m + m := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, by simpa using hj⟩
  | succ n ih =>
    by_cases h : j ≤ (n + 1) * m
    · obtain ⟨i, hi, h₁, h₂⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, h₁, h₂⟩
    · exact ⟨n + 1, le_rfl, (not_le.1 h).le,
        le_trans hj (le_of_eq (by ring))⟩
theorem exists_face_of_notMem_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected)
    {u w : Plane} (hu : u ∉ A) (hw : w ∉ A) :
    ∃ F : Set Plane, IsOpen F ∧ IsConnected F ∧ u ∈ F ∧ w ∈ F ∧ Disjoint F A := by
  obtain ⟨α, hα, hinj, rfl⟩ := hA
  have hAc : IsCompact (α '' I) := isCompact_image_of_subset_I hα subset_rfl isCompact_I.isClosed
  have hpair : IsCompact ({u, w} : Set Plane) :=
    ((Set.finite_singleton w).insert u).isCompact
  have hdisj : Disjoint ({u, w} : Set Plane) (α '' I) := by
    rw [Set.disjoint_left]
    intro z hz hzA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [hu hzA, hw hzA]
  obtain ⟨ρ, hρ, hbound⟩ := Plane.exists_dist_pos hpair hAc hdisj
  set d : ℝ := ρ / 8 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  have hfar4 : ∀ z ∈ ({u, w} : Set Plane), ∀ y ∈ α '' I, 4 * d < Plane.supDist z y := by
    intro z hz y hy
    have hlt := lt_supDist_of_le_dist hρ (hbound z hz y hy)
    rw [hd_def]; linarith
  obtain ⟨m₁, hm₁, hmesh₁⟩ := exists_mesh hα hd 3 (by norm_num)
  obtain ⟨n, hK⟩ : ∃ n, 3 * m₁ = n + 1 := ⟨3 * m₁ - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  rw [hK] at hmesh₁
  obtain ⟨ρ', hρ', hsep⟩ := exists_pos_dist_nonadjacent hα hinj (n := n + 1)
  set δ : ℝ := min d ρ' with hδ_def
  have hδ : 0 < δ := lt_min hd hρ'
  have hδd : δ ≤ d := min_le_left _ _
  have hδρ : δ ≤ ρ' := min_le_right _ _
  obtain ⟨m, hm, hmesh₂⟩ := exists_mesh hα (by linarith : (0 : ℝ) < δ / 4) (n + 1) (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Plane, ∀ j, c j = α (sample ((n + 1) * m) j) := ⟨_, fun _ => rfl⟩
  set r : ℝ := δ / 4 with hr_def
  have hr : 0 < r := by rw [hr_def]; linarith
  have hstep : ∀ q < (n + 1) * m, Plane.supDist (c q) (c (q + 1)) < r := by
    intro q hq
    have hmem : sample ((n + 1) * m) (q + 1) ∈
        Icc (sample ((n + 1) * m) q) (sample ((n + 1) * m) (q + 1)) :=
      ⟨sample_mono (Nat.le_succ q), le_rfl⟩
    have hlt := hmesh₂ q hq _ hmem
    rw [Plane.supDist_comm, hc, hc]
    exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) hlt
  have hcell : ∀ p j, p * m ≤ j → j ≤ p * m + m → c j ∈ subarcCell α (n + 1) p := by
    intro p j h₁ h₂
    refine ⟨sample ((n + 1) * m) j, sample_mem_Icc_of_block hm h₁ ?_, (hc j).symm⟩
    calc j ≤ p * m + m := h₂
      _ = (p + 1) * m := by ring
  have hfarblock : ∀ p q, p ≤ n → q ≤ n → p + 1 < q →
      ∀ j, p * m ≤ j → j ≤ p * m + m → ∀ j', q * m ≤ j' → j' ≤ q * m + m →
        2 * r < Plane.supDist (c j) (c j') := by
    intro p q hp hq hpq j hj hj' k hk hk'
    have hdist := hsep p (by omega) q (by omega) (by omega) _ (hcell p j hj hj')
      _ (hcell q k hk hk')
    have hlt := lt_supDist_of_le_dist hρ' hdist
    rw [hr_def]; linarith
  have hchain := isPlaneChain_familyChain (c := c) (N := (n + 1) * m) (m := m) (r := r) (n := n)
    h2c hr hn (le_of_eq (by ring)) hstep hfarblock
  have hcpm : ∀ p, c (p * m) = α (sample (n + 1) p) := fun p => by
    rw [hc, sample_mul (k := n + 1) hm]
  have hnear : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) < 2 * d := by
    intro p hp j h₁ h₂
    have base : ∀ q, q < n + 1 → ∀ k, q * m ≤ k → k ≤ q * m + m →
        Plane.supDist (c k) (α (sample (n + 1) q)) < d := by
      intro q hq k hk hk'
      have hmem : sample ((n + 1) * m) k ∈ Icc (sample (n + 1) q) (sample (n + 1) (q + 1)) :=
        sample_mem_Icc_of_block hm hk (by calc k ≤ q * m + m := hk'
          _ = (q + 1) * m := by ring)
      have hlt := hmesh₁ q hq _ hmem
      rw [hc]
      exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) hlt
    by_cases hcase : j ≤ p * m + m
    · have := base p (by omega) j h₁ hcase
      rw [hcpm]; linarith
    ·
      have h₁' : (p + 1) * m ≤ j := by
        have : (p + 1) * m = p * m + m := by ring
        omega
      have h₂' : j ≤ (p + 1) * m + m := by
        have : (p + 1) * m = p * m + m := by ring
        omega
      have hA' := base (p + 1) (by omega) j h₁' h₂'
      have hB' : Plane.supDist (α (sample (n + 1) (p + 1))) (α (sample (n + 1) p)) < d := by
        have hmem : sample (n + 1) (p + 1) ∈
            Icc (sample (n + 1) p) (sample (n + 1) (p + 1)) :=
          ⟨sample_mono (Nat.le_succ p), le_rfl⟩
        exact lt_of_le_of_lt (Plane.supDist_eq_dist_le _ _) (hmesh₁ p (by omega) _ hmem)
      have htri := Plane.supDist_triangle (c j) (α (sample (n + 1) (p + 1))) (c (p * m))
      rw [hcpm] at htri ⊢
      linarith
  have hcontain : ∀ p, p + 1 ≤ n → ∀ j, p * m ≤ j → j ≤ p * m + m + m →
      Plane.supDist (c j) (c (p * m)) + r ≤ 3 * d := by
    intro p hp j h₁ h₂
    have := hnear p hp j h₁ h₂
    rw [hr_def]; linarith
  have hxfar : ∀ z ∈ ({u, w} : Set Plane), ∀ p, p + 1 ≤ n →
      3 * d < Plane.supDist z (c (p * m)) := by
    intro z hz p hp
    have hmemA : c (p * m) ∈ α '' I :=
      ⟨sample (n + 1) p, sample_mem_I (by omega), (hcpm p).symm⟩
    have := hfar4 z hz _ hmemA
    linarith
  have hmemu : u ∈ ({u, w} : Set Plane) := Or.inl rfl
  have hmemw : w ∈ ({u, w} : Set Plane) := Or.inr rfl
  have houtu := outer_face_familyChain hchain
    (outerOnPairs_familyChain hcontain (hxfar u hmemu))
  have houtw := outer_face_familyChain hchain
    (outerOnPairs_familyChain hcontain (hxfar w hmemw))
  haveI : (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n).Finite :=
    hchain.block_finite (i := 0) (m := n) (by omega)
  have hdraw : Graph.IsDrawing (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n)
      segmentDrawing := hchain.block_isDrawing (by omega)
  have hface := Graph.unbounded_face_unique hdraw houtw.2 houtu.2
  have hmiss : Disjoint (Graph.face (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n)
      segmentDrawing u) (α '' I) := by
    rw [Set.disjoint_right]
    intro z hz hzF
    obtain ⟨j, hjr, hzj⟩ := Set.mem_iUnion₂.1
      (image_subset_iUnion_closedSquare (α := α) (n := (n + 1) * m) (by positivity) hmesh₂ hz)
    rw [Finset.mem_range] at hjr
    obtain ⟨i, hi, h₁, h₂⟩ := exists_block_index (j := j) (n := n) (m := m) (by omega)
    have hle₁ : familySquare c ((n + 1) * m) r j ≤ familyChain c ((n + 1) * m) m r i :=
      Graph.le_chainUnion (G := familyOverlay c ((n + 1) * m) r)
        (fun _ _ _ => familySquare_le) h₁ h₂
    have hle₂ : familyChain c ((n + 1) * m) m r i ≤
        Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n :=
      Graph.le_chainUnion (G := familyOverlay c ((n + 1) * m) r)
        (fun _ _ _ => familyChain_le) (Nat.zero_le _) (by omega)
    have hfrsub : frontier (Plane.closedSquare (c j) r) ⊆
        Graph.pointSet (Graph.chainUnion (familyChain c ((n + 1) * m) m r) 0 n) segmentDrawing := by
      rw [← pointSet_familySquare (c := c) hr (le_of_lt hjr)]
      exact Graph.pointSet_mono (hle₁.trans hle₂)
    have hzj' : Plane.supDist z (c j) ≤ r := by rw [hc]; exact hzj
    rcases lt_or_eq_of_le hzj' with hlt | heq
    · exact notMem_face_of_mem_openSquare hfrsub houtu.2 hlt hzF
    · exact (Graph.face_subset_exterior _ _ _ hzF)
        (hfrsub (by rw [Plane.frontier_closedSquare]; exact heq))
  exact ⟨_, hdraw.isOpen_face u, Graph.isConnected_face houtu.1, Graph.mem_face houtu.1,
    hface ▸ Graph.mem_face houtw.1, hmiss⟩
theorem exists_simple_poly_compl_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected)
    {u w : Plane} (huw : u ≠ w) (hu : u ∉ A) (hw : w ∉ A) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P u w ∧ P ⊆ Aᶜ := by
  obtain ⟨F, hFopen, hFconn, huF, hwF, hFA⟩ := exists_face_of_notMem_arc hA h2c hu hw
  obtain ⟨P, hPpoly, hParc, hPsub⟩ :=
    exists_simple_arc_of_polyAccessible hFopen hFconn.isPreconnected huw
      (polyAccessible_of_mem huF) (polyAccessible_of_mem hwF)
  refine ⟨P, hPpoly, hParc, fun z hz => ?_⟩
  by_cases hzuw : z = u ∨ z = w
  · rcases hzuw with rfl | rfl
    exacts [hu, hw]
  · exact Set.disjoint_left.1 hFA (hPsub ⟨hz, by simpa using hzuw⟩)
theorem isConnected_compl_arc {A : Set Plane} (hA : IsArc A) (h2c : SquaresTwoConnected) :
    IsConnected Aᶜ := by
  refine ⟨?_, isPreconnected_of_forall_pair fun z hz y hy => ?_⟩
  ·
    obtain ⟨s, -, hs⟩ := Plane.exists_closedSquare_of_isBounded hA.isCompact.isBounded
    obtain ⟨t, ht⟩ := (Plane.isConnected_beyondSquare s).nonempty
    rw [Plane.beyondSquare_eq_compl] at ht
    exact ⟨t, fun htA => ht (hs htA)⟩
  · obtain ⟨F, -, hFconn, hzF, hyF, hFA⟩ := exists_face_of_notMem_arc hA h2c hz hy
    exact ⟨F, fun v hv => Set.disjoint_left.1 hFA hv, hzF, hyF, hFconn.isPreconnected⟩
end Schoenflies
end


-- === MOD: Schoenflies.SquareCycle ===
section
open Metric Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G H : Graph α β} {f g : α → ℝ} {u v w x : α} {e : β}
  {W W₁ W₂ : List β}
public inductive IsIncWalk (G : Graph α β) (f : α → ℝ) : α → List β → α → Prop
  | nil {x : α} (hx : x ∈ V(G)) : G.IsIncWalk f x [] x
  | cons {u w v : α} {e : β} {W : List β} (hl : G.IsLink e u w) (hf : f u < f w)
      (hW : G.IsIncWalk f w W v) : G.IsIncWalk f u (e :: W) v
namespace IsIncWalk
theorem isWalk (h : G.IsIncWalk f u W v) : G.IsWalk u W v := by
  induction h with
  | nil hx => exact .nil hx
  | cons hl _ _ ih => exact .cons hl ih
theorem source_le (h : G.IsIncWalk f u W v) : ∀ x ∈ G.walkVertices u W, f u ≤ f x := by
  induction h with
  | nil hy =>
    intro x hx
    rw [walkVertices_nil, mem_singleton_iff] at hx
    exact le_of_eq (by rw [hx])
  | @cons u w v e W hl hf _ ih =>
    intro x hx
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    · exact le_rfl
    · exact hf.le.trans (ih x hx')
theorem le_target (h : G.IsIncWalk f u W v) : ∀ x ∈ G.walkVertices u W, f x ≤ f v := by
  induction h with
  | nil hy =>
    intro x hx
    rw [walkVertices_nil, mem_singleton_iff] at hx
    exact le_of_eq (by rw [hx])
  | @cons u w v e W hl hf hW ih =>
    intro x hx
    rcases mem_walkVertices_cons hl hx with rfl | hx'
    · exact hf.le.trans (ih w mem_walkVertices_self)
    · exact ih x hx'
theorem isPath (h : G.IsIncWalk f u W v) : G.IsPath u W v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hf hW ih =>
    refine .cons hl ih fun hmem => ?_
    exact absurd (hW.source_le u hmem) (not_le.2 hf)
theorem mono (hHG : H ≤ G) (h : H.IsIncWalk f u W v) : G.IsIncWalk f u W v := by
  induction h with
  | nil hx => exact .nil (hHG.vertexSet_mono hx)
  | cons hl hf _ ih => exact .cons (hl.mono hHG) hf ih
theorem append (h₁ : G.IsIncWalk f u W₁ w) (h₂ : G.IsIncWalk f w W₂ v) :
    G.IsIncWalk f u (W₁ ++ W₂) v := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hl hf _ ih => exact .cons hl hf (ih h₂)
theorem congr_walkVertices (h : G.IsIncWalk f u W v)
    (hfg : ∀ x ∈ G.walkVertices u W, f x = g x) : G.IsIncWalk g u W v := by
  induction h with
  | nil hx => exact .nil hx
  | @cons u w v e W hl hf hW ih =>
    refine .cons hl ?_ (ih fun x hx => hfg x (mem_walkVertices_cons_of_mem hl hx))
    rw [← hfg u mem_walkVertices_self,
      ← hfg w (mem_walkVertices_cons_of_mem hl mem_walkVertices_self)]
    exact hf
theorem const_add (h : G.IsIncWalk f u W v) (t : ℝ) :
    G.IsIncWalk (fun x => t + f x) u W v := by
  induction h with
  | nil hx => exact .nil hx
  | cons hl hf _ ih => exact .cons hl (by linarith) ih
theorem eq_nil_of_eq (h : G.IsIncWalk f u W u) : W = [] := h.isPath.eq_nil_of_eq
theorem split_last (h : G.IsIncWalk f u W v) (huv : u ≠ v) :
    ∃ (W' : List β) (e : β) (z : α), W = W' ++ [e] ∧ G.IsIncWalk f u W' z ∧
      G.IsLink e z v ∧ f z < f v := by
  induction h with
  | nil hx => exact absurd rfl huv
  | @cons u w v e W hl hf hW ih =>
    by_cases hwv : w = v
    · subst hwv
      obtain rfl : W = [] := hW.eq_nil_of_eq
      exact ⟨[], e, u, by simp, .nil hl.left_mem, hl, hf⟩
    · obtain ⟨W', e', z, rfl, h₁, h₂, h₃⟩ := ih hwv
      exact ⟨e :: W', e', z, by simp, .cons hl hf h₁, h₂, h₃⟩
end IsIncWalk
end Graph
namespace Schoenflies
open Plane
variable {a b p : Plane} {E : Set Piece}
theorem exists_mem_segment_dist (hab : a ≠ b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ dist a b) :
    ∃ x ∈ segment ℝ a b, dist a x = t := by
  have hd : 0 < dist a b := dist_pos.2 hab
  refine ⟨AffineMap.lineMap a b (t / dist a b), ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨t / dist a b, ⟨by positivity, by rw [div_le_one hd]; exact ht1⟩, rfl⟩
  · rw [dist_left_lineMap_of_nonneg a b (by positivity)]
    field_simp
theorem dist_le_dist_of_mem_segment {x : Plane} (hab : a ≠ b) (hx : x ∈ segment ℝ a b) :
    dist a x ≤ dist a b :=
  (dist_le_of_mem_segment hab (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    (by rw [dist_self]; exact dist_nonneg) hx).2
theorem exists_ordered_ends (a : Plane) (Q : Piece) :
    ∃ u v : Plane, ((u = Q.1 ∧ v = Q.2) ∨ (u = Q.2 ∧ v = Q.1)) ∧ dist a u ≤ dist a v ∧
      segment ℝ u v = Q.seg ∧ openSegment ℝ u v = Q.interior := by
  rcases le_total (dist a Q.1) (dist a Q.2) with h | h
  · exact ⟨Q.1, Q.2, Or.inl ⟨rfl, rfl⟩, h, rfl, rfl⟩
  · exact ⟨Q.2, Q.1, Or.inr ⟨rfl, rfl⟩, h, segment_symm ℝ _ _, openSegment_symm ℝ _ _⟩
theorem ne_of_ordered_ends {Q : Piece} {u v : Plane} (hQ : Q.Nondeg)
    (h : (u = Q.1 ∧ v = Q.2) ∨ (u = Q.2 ∧ v = Q.1)) : u ≠ v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hQ, fun e => hQ e.symm]
public structure IsPieceChain (a b p : Plane) (E : Set Piece) : Prop where
  finite : E.Finite
  nondeg : ∀ Q ∈ E, Q.Nondeg
  sub : ∀ Q ∈ E, Q.seg ⊆ segment ℝ p b
  memP : p ∈ segment ℝ a b
  ends : ∀ Q ∈ E, ∀ z, (z = Q.1 ∨ z = Q.2) → ∀ Q' ∈ E, z ∉ Q'.interior
  disj : ∀ Q ∈ E, ∀ Q' ∈ E, Q ≠ Q' → ∀ x, x ∈ Q.interior → x ∉ Q'.interior
  cover : ∀ x ∈ segment ℝ p b, x ≠ b → ∃ Q ∈ E, x ∈ Q.seg
namespace IsPieceChain
variable (hC : IsPieceChain a b p E)
include hC
theorem segment_subset : segment ℝ p b ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset hC.memP (right_mem_segment ℝ a b)
theorem sub_ab : ∀ Q ∈ E, Q.seg ⊆ segment ℝ a b :=
  fun Q hQ => (hC.sub Q hQ).trans hC.segment_subset
theorem notMem_interior (hab : a ≠ b) : ∀ Q ∈ E, p ∉ Q.interior := by
  intro Q hQ hmem
  obtain ⟨u, v, hends, huv, -, hint⟩ := exists_ordered_ends a Q
  have hu : u ∈ segment ℝ a b := by
    refine hC.sub_ab Q hQ ?_
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hv : v ∈ segment ℝ a b := by
    refine hC.sub_ab Q hQ ?_
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [right_mem_segment ℝ _ _, left_mem_segment ℝ _ _]
  have hup : dist a p ≤ dist a u := by
    refine (dist_le_of_mem_segment hab hC.memP (right_mem_segment ℝ a b)
      (dist_le_dist_of_mem_segment hab hC.memP) ?_).1
    refine hC.sub Q hQ ?_
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have := dist_lt_of_mem_openSegment hab hu hv (ne_of_ordered_ends (hC.nondeg Q hQ) hends) huv
    (hint ▸ hmem)
  linarith [this.1]
end IsPieceChain
theorem exists_next_piece (hab : a ≠ b) (hfin : E.Finite)
    (hsub : ∀ Q ∈ E, Q.seg ⊆ segment ℝ a b) (hp : p ∈ segment ℝ a b)
    (hpnot : ∀ Q ∈ E, p ∉ Q.interior)
    (hcover : ∀ x ∈ segment ℝ p b, x ≠ b → ∃ Q ∈ E, x ∈ Q.seg) (hpb : p ≠ b) :
    ∃ Q ∈ E, ∃ w, ((p = Q.1 ∧ w = Q.2) ∨ (p = Q.2 ∧ w = Q.1)) ∧ dist a p < dist a w := by
  have hbseg : b ∈ segment ℝ a b := right_mem_segment ℝ a b
  have hpb' : dist a p < dist a b :=
    lt_of_le_of_ne (dist_le_dist_of_mem_segment hab hp)
      fun h => hpb (eq_of_dist_left_eq hab hp hbseg h)
  have hendsfin : {z : Plane | ∃ Q ∈ E, z = Q.1 ∨ z = Q.2}.Finite := by
    refine Set.Finite.subset ((hfin.image (fun Q : Piece => Q.1)).union
      (hfin.image (fun Q : Piece => Q.2))) ?_
    rintro z ⟨Q, hQ, rfl | rfl⟩
    exacts [Or.inl ⟨Q, hQ, rfl⟩, Or.inr ⟨Q, hQ, rfl⟩]
  set D : Set ℝ := (fun z => dist a z) '' {z : Plane | ∃ Q ∈ E, z = Q.1 ∨ z = Q.2} ∪
    {dist a b} with hD
  have hDfin : D.Finite := (hendsfin.image _).union (Set.finite_singleton _)
  set D' : Set ℝ := {t ∈ D | dist a p < t} with hD'
  obtain ⟨m, hmD', hmmin⟩ := Set.exists_min_image D' id (hDfin.subset fun _ ht => ht.1)
    ⟨dist a b, Or.inr rfl, hpb'⟩
  have hmlt : dist a p < m := hmD'.2
  have hmle : m ≤ dist a b := hmmin _ ⟨Or.inr rfl, hpb'⟩
  obtain ⟨x, hxseg, hxd⟩ := exists_mem_segment_dist hab
    (t := (dist a p + m) / 2) (by linarith [dist_nonneg (x := a) (y := p)]) (by linarith)
  have hxlt : dist a x < m := by rw [hxd]; linarith
  have hxgt : dist a p < dist a x := by rw [hxd]; linarith
  have hxpb : x ∈ segment ℝ p b :=
    mem_segment_of_dist_le hab hp hbseg hxseg hxgt.le (by linarith)
  have hxb : x ≠ b := fun h => by rw [h] at hxlt; linarith
  obtain ⟨Q, hQE, hxQ⟩ := hcover x hxpb hxb
  obtain ⟨u, v, hends, huv, hseg, hint⟩ := exists_ordered_ends a Q
  have humem : u = Q.1 ∨ u = Q.2 := by
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inl rfl, .inr rfl]
  have hvmem : v = Q.1 ∨ v = Q.2 := by
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [.inr rfl, .inl rfl]
  have hu : u ∈ segment ℝ a b := by
    refine hsub Q hQE ?_
    rcases humem with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hv : v ∈ segment ℝ a b := by
    refine hsub Q hQE ?_
    rcases hvmem with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨hux, hxv⟩ := dist_le_of_mem_segment hab hu hv huv (hseg ▸ hxQ)
  have hulep : dist a u ≤ dist a p := by
    by_contra hcon
    have : dist a u ∈ D' := ⟨Or.inl ⟨u, ⟨Q, hQE, humem⟩, rfl⟩, lt_of_not_ge hcon⟩
    have := hmmin _ this
    simp only [id] at this
    linarith
  have hpleu : dist a p ≤ dist a u := by
    by_contra hcon
    exact hpnot Q hQE (hint ▸ mem_openSegment_of_dist_lt hab hu hv hp (lt_of_not_ge hcon)
      (by linarith))
  have hpu : u = p := eq_of_dist_left_eq hab hu hp (le_antisymm hulep hpleu)
  subst hpu
  refine ⟨Q, hQE, v, ?_, by linarith⟩
  rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [Or.inl ⟨h₁, h₂⟩, Or.inr ⟨h₁, h₂⟩]
theorem mem_seg_of_end {Q : Piece} {z : Plane} (h : z = Q.1 ∨ z = Q.2) : z ∈ Q.seg := by
  rcases h with rfl | rfl
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
theorem exists_incWalk_of_chain {G : Graph Plane Piece} (hab : a ≠ b) (hbG : b ∈ V(G)) :
    ∀ (n : ℕ) (p : Plane) (E : Set Piece), E.ncard = n → IsPieceChain a b p E →
      (∀ Q ∈ E, G.IsLink Q Q.1 Q.2) →
      ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ E) ∧ G.IsIncWalk (fun z => dist a z) p W b := by
  have hbseg : b ∈ segment ℝ a b := right_mem_segment ℝ a b
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p E hcard hC hlink
  by_cases hpb : p = b
  ·
    subst hpb
    have hE : E = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro Q hQ
      have h1 := hC.sub Q hQ
      rw [segment_same] at h1
      exact hC.nondeg Q hQ
        ((h1 (left_mem_segment ℝ Q.1 Q.2)).trans (h1 (right_mem_segment ℝ Q.1 Q.2)).symm)
    exact ⟨[], by simp [hE], .nil hbG⟩
  · obtain ⟨Q, hQE, w, hQw, hlt⟩ := exists_next_piece hab hC.finite hC.sub_ab hC.memP
      (hC.notMem_interior hab) hC.cover hpb
    have hwQ : w = Q.1 ∨ w = Q.2 := by
      rcases hQw with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [.inr rfl, .inl rfl]
    have hpQ : p = Q.1 ∨ p = Q.2 := by
      rcases hQw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl rfl, .inr rfl]
    have hQseg : Q.seg = segment ℝ p w := by
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, segment_symm ℝ _ _]
    have hQint : Q.interior = openSegment ℝ p w := by
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, openSegment_symm ℝ _ _]
    have hlinkQ : G.IsLink Q p w := by
      have := hlink Q hQE
      rcases hQw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, this.symm]
    have hwpb : w ∈ segment ℝ p b := hC.sub Q hQE (mem_seg_of_end hwQ)
    have hwab : w ∈ segment ℝ a b := hC.segment_subset hwpb
    have hwsub : segment ℝ w b ⊆ segment ℝ p b :=
      (convex_segment p b).segment_subset hwpb (right_mem_segment ℝ p b)
    have hcov' : ∀ x ∈ segment ℝ w b, x ≠ b → ∃ R ∈ E \ {Q}, x ∈ R.seg := by
      intro x hx hxb
      obtain ⟨R, hRE, hxR⟩ := hC.cover x (hwsub hx) hxb
      by_cases hRQ : R = Q
      ·
        subst hRQ
        have hxw : x = w := by
          have h1 : dist a x ≤ dist a w :=
            (dist_le_of_mem_segment hab hC.memP hwab hlt.le (hQseg ▸ hxR)).2
          have h2 : dist a w ≤ dist a x :=
            (dist_le_of_mem_segment hab hwab hbseg
              (dist_le_dist_of_mem_segment hab hwab) hx).1
          exact eq_of_dist_left_eq hab (hC.segment_subset (hwsub hx)) hwab (le_antisymm h1 h2)
        subst hxw
        obtain ⟨R', hR'E, w', hR'w, hlt'⟩ := exists_next_piece hab hC.finite hC.sub_ab hwab
          (fun S hS => hC.ends R hRE x hwQ S hS)
          (fun y hy hyb => hC.cover y (hwsub hy) hyb) hxb
        refine ⟨R', ⟨hR'E, ?_⟩, mem_seg_of_end (by
          rcases hR'w with ⟨h, -⟩ | ⟨h, -⟩
          exacts [.inl h, .inr h])⟩
        intro hmem
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        have : x = p ∨ w' = p := by
          rcases hR'w with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hQw with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
          exacts [Or.inl (e₁.trans f₁.symm), Or.inr (e₂.trans f₁.symm),
            Or.inr (e₂.trans f₁.symm), Or.inl (e₁.trans f₁.symm)]
        rcases this with h | h
        · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [h] at hlt'; linarith
      · exact ⟨R, ⟨hRE, by simpa using hRQ⟩, hxR⟩
    have hsub' : ∀ R ∈ E \ {Q}, R.seg ⊆ segment ℝ w b := by
      rintro R ⟨hRE, hRQ⟩ y hy
      rw [Set.mem_singleton_iff] at hRQ
      obtain ⟨u, v, hends, huv, hseg, hint⟩ := exists_ordered_ends a R
      have hu : u ∈ segment ℝ a b :=
        hC.sub_ab R hRE (mem_seg_of_end (by
          rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [.inl rfl, .inr rfl]))
      have hv : v ∈ segment ℝ a b :=
        hC.sub_ab R hRE (mem_seg_of_end (by
          rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [.inr rfl, .inl rfl]))
      have hpu : dist a p ≤ dist a u :=
        (dist_le_of_mem_segment hab hC.memP hbseg (dist_le_dist_of_mem_segment hab hC.memP)
          (hC.sub R hRE (mem_seg_of_end (by
            rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
            exacts [.inl rfl, .inr rfl])))).1
      have huv' : dist a u < dist a v :=
        lt_of_le_of_ne huv fun h =>
          ne_of_ordered_ends (hC.nondeg R hRE) hends (eq_of_dist_left_eq hab hu hv h)
      have hwnot : w ∉ openSegment ℝ u v := hint ▸ hC.ends Q hQE w hwQ R hRE
      have hdi : dist a w ≤ dist a u ∨ dist a v ≤ dist a w := by
        by_contra hcon
        push Not at hcon
        exact hwnot (mem_openSegment_of_dist_lt hab hu hv hwab hcon.1 hcon.2)
      rcases hdi with hdi | hdi
      · obtain ⟨h1, h2⟩ := dist_le_of_mem_segment hab hu hv huv (hseg ▸ hy)
        exact mem_segment_of_dist_le hab hwab hbseg (hC.sub_ab R hRE hy) (hdi.trans h1)
          (h2.trans (dist_le_dist_of_mem_segment hab hv))
      ·
        exfalso
        obtain ⟨y', hy'seg, hy'd⟩ := exists_mem_segment_dist hab
          (t := (dist a u + dist a v) / 2) (by linarith [dist_nonneg (x := a) (y := u)])
          (by linarith [dist_le_dist_of_mem_segment hab hv])
        refine hC.disj R hRE Q hQE hRQ y' ?_ ?_
        · exact hint ▸ mem_openSegment_of_dist_lt hab hu hv hy'seg
            (by rw [hy'd]; linarith) (by rw [hy'd]; linarith)
        · exact hQint ▸ mem_openSegment_of_dist_lt hab hC.memP hwab hy'seg
            (by rw [hy'd]; linarith) (by rw [hy'd]; linarith)
    have hC' : IsPieceChain a b w (E \ {Q}) :=
      { finite := hC.finite.subset Set.sdiff_subset
        nondeg := fun R hR => hC.nondeg R hR.1
        sub := hsub'
        memP := hwab
        ends := fun R hR z hz R' hR' => hC.ends R hR.1 z hz R' hR'.1
        disj := fun R hR R' hR' hne => hC.disj R hR.1 R' hR'.1 hne
        cover := hcov' }
    have hcard' : (E \ {Q}).ncard < n := by
      rw [← hcard]; exact Set.ncard_sdiff_singleton_lt_of_mem hQE hC.finite
    obtain ⟨W, hWmem, hWwalk⟩ :=
      ih _ hcard' w (E \ {Q}) rfl hC' (fun R hR => hlink R hR.1)
    refine ⟨Q :: W, fun R => ?_, .cons hlinkQ hlt hWwalk⟩
    simp only [List.mem_cons, hWmem, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨h, -⟩)
      exacts [hQE, h]
    · intro hR
      by_cases h : R = Q
      · exact Or.inl h
      · exact Or.inr ⟨hR, h⟩
variable {c z : Plane} {r : ℝ}
open Plane
theorem dist_eq_abs_fst {z w : Plane} (h : z 1 = w 1) : dist z w = |z 0 - w 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h, sub_self,
    abs_zero]
  rw [show |z 0 - w 0| ^ 2 + (0 : ℝ) ^ 2 = |z 0 - w 0| ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_abs]
theorem dist_eq_abs_snd {z w : Plane} (h : z 0 = w 0) : dist z w = |z 1 - w 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h, sub_self,
    abs_zero]
  rw [show (0 : ℝ) ^ 2 + |z 1 - w 1| ^ 2 = |z 1 - w 1| ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_abs]
theorem dist_sqNE_sqNW (c : Plane) (hr : 0 ≤ r) : dist (sqNE c r) (sqNW c r) = 2 * r := by
  rw [dist_eq_abs_fst (by simp)]
  simp only [sqNE_zero, sqNW_zero]
  rw [show c 0 + r - (c 0 - r) = 2 * r by ring, abs_of_nonneg (by linarith)]
theorem dist_sqNW_sqSW (c : Plane) (hr : 0 ≤ r) : dist (sqNW c r) (sqSW c r) = 2 * r := by
  rw [dist_eq_abs_snd (by simp)]
  simp only [sqNW_one, sqSW_one]
  rw [show c 1 + r - (c 1 - r) = 2 * r by ring, abs_of_nonneg (by linarith)]
theorem dist_sqSW_sqSE (c : Plane) (hr : 0 ≤ r) : dist (sqSW c r) (sqSE c r) = 2 * r := by
  rw [dist_eq_abs_fst (by simp)]
  simp only [sqSW_zero, sqSE_zero]
  rw [show c 0 - r - (c 0 + r) = -(2 * r) by ring, abs_neg, abs_of_nonneg (by linarith)]
theorem dist_sqSE_sqNE (c : Plane) (hr : 0 ≤ r) : dist (sqSE c r) (sqNE c r) = 2 * r := by
  rw [dist_eq_abs_snd (by simp)]
  simp only [sqSE_one, sqNE_one]
  rw [show c 1 - r - (c 1 + r) = -(2 * r) by ring, abs_neg, abs_of_nonneg (by linarith)]
theorem dist_sqNE_of_mem_top (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNE c r) (sqNW c r)) :
    dist (sqNE c r) z = c 0 + r - z 0 := by
  rw [mem_seg_top hr] at hz
  rw [dist_eq_abs_fst (by simp [hz.1]), sqNE_zero,
    abs_of_nonneg (by have := (abs_le.1 hz.2).2; linarith)]
theorem dist_sqNW_of_mem_left (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNW c r) (sqSW c r)) :
    dist (sqNW c r) z = c 1 + r - z 1 := by
  rw [mem_seg_left hr] at hz
  rw [dist_eq_abs_snd (by simp [hz.1]), sqNW_one,
    abs_of_nonneg (by have := (abs_le.1 hz.2).2; linarith)]
theorem dist_sqSW_of_mem_bottom (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    dist (sqSW c r) z = z 0 - (c 0 - r) := by
  rw [mem_seg_bottom hr] at hz
  rw [dist_eq_abs_fst (by simp [hz.1]), sqSW_zero, abs_sub_comm,
    abs_of_nonneg (by have := (abs_le.1 hz.2).1; linarith)]
theorem dist_sqSE_of_mem_right (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqSE c r) (sqNE c r)) :
    dist (sqSE c r) z = z 1 - (c 1 - r) := by
  rw [mem_seg_right hr] at hz
  rw [dist_eq_abs_snd (by simp [hz.1]), sqSE_one, abs_sub_comm,
    abs_of_nonneg (by have := (abs_le.1 hz.2).1; linarith)]
theorem eq_sqNW_of_mem_top_left (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNE c r) (sqNW c r))
    (h₂ : z ∈ segment ℝ (sqNW c r) (sqSW c r)) : z = sqNW c r := by
  rw [mem_seg_top hr] at h₁
  rw [mem_seg_left hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]
theorem notMem_top_of_mem_bottom (hr : 0 < r) (h₁ : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    z ∉ segment ℝ (sqNE c r) (sqNW c r) := by
  rw [mem_seg_bottom hr.le] at h₁
  rw [mem_seg_top hr.le]
  rintro ⟨h, -⟩
  rw [h₁.1] at h
  linarith
theorem eq_sqNE_of_mem_top_right (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNE c r) (sqNW c r))
    (h₂ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) : z = sqNE c r := by
  rw [mem_seg_top hr] at h₁
  rw [mem_seg_right hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]
theorem eq_sqSW_of_mem_left_bottom (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqNW c r) (sqSW c r))
    (h₂ : z ∈ segment ℝ (sqSW c r) (sqSE c r)) : z = sqSW c r := by
  rw [mem_seg_left hr] at h₁
  rw [mem_seg_bottom hr] at h₂
  ext i
  fin_cases i
  exacts [h₁.1, h₂.1]
theorem notMem_left_of_mem_right (hr : 0 < r) (h₁ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) :
    z ∉ segment ℝ (sqNW c r) (sqSW c r) := by
  rw [mem_seg_right hr.le] at h₁
  rw [mem_seg_left hr.le]
  rintro ⟨h, -⟩
  rw [h₁.1] at h
  linarith
theorem eq_sqSE_of_mem_bottom_right (hr : 0 ≤ r) (h₁ : z ∈ segment ℝ (sqSW c r) (sqSE c r))
    (h₂ : z ∈ segment ℝ (sqSE c r) (sqNE c r)) : z = sqSE c r := by
  rw [mem_seg_bottom hr] at h₁
  rw [mem_seg_right hr] at h₂
  ext i
  fin_cases i
  exacts [h₂.1, h₁.1]
open scoped Classical in
public noncomputable def sqCoord (c : Plane) (r : ℝ) (z : Plane) : ℝ :=
  if z ∈ segment ℝ (sqNE c r) (sqNW c r) then dist (sqNE c r) z
  else if z ∈ segment ℝ (sqNW c r) (sqSW c r) then 2 * r + dist (sqNW c r) z
  else if z ∈ segment ℝ (sqSW c r) (sqSE c r) then 4 * r + dist (sqSW c r) z
  else 6 * r + dist (sqSE c r) z
theorem sqCoord_top (hz : z ∈ segment ℝ (sqNE c r) (sqNW c r)) :
    sqCoord c r z = dist (sqNE c r) z := by
  classical
  rw [sqCoord, if_pos hz]
theorem sqCoord_left (hr : 0 ≤ r) (hz : z ∈ segment ℝ (sqNW c r) (sqSW c r)) :
    sqCoord c r z = 2 * r + dist (sqNW c r) z := by
  classical
  by_cases htop : z ∈ segment ℝ (sqNE c r) (sqNW c r)
  ·
    obtain rfl := eq_sqNW_of_mem_top_left hr htop hz
    rw [sqCoord, if_pos htop, dist_sqNE_sqNW c hr, dist_self, add_zero]
  · rw [sqCoord, if_neg htop, if_pos hz]
theorem sqCoord_bottom (hr : 0 < r) (hz : z ∈ segment ℝ (sqSW c r) (sqSE c r)) :
    sqCoord c r z = 4 * r + dist (sqSW c r) z := by
  classical
  have htop : z ∉ segment ℝ (sqNE c r) (sqNW c r) := notMem_top_of_mem_bottom hr hz
  by_cases hleft : z ∈ segment ℝ (sqNW c r) (sqSW c r)
  · obtain rfl := eq_sqSW_of_mem_left_bottom hr.le hleft hz
    rw [sqCoord, if_neg htop, if_pos hleft, dist_sqNW_sqSW c hr.le, dist_self, add_zero]
    ring
  · rw [sqCoord, if_neg htop, if_neg hleft, if_pos hz]
theorem sqCoord_right (hr : 0 < r) (hz : z ∈ segment ℝ (sqSE c r) (sqNE c r))
    (hne : z ≠ sqNE c r) : sqCoord c r z = 6 * r + dist (sqSE c r) z := by
  classical
  have htop : z ∉ segment ℝ (sqNE c r) (sqNW c r) :=
    fun h => hne (eq_sqNE_of_mem_top_right hr.le h hz)
  have hleft : z ∉ segment ℝ (sqNW c r) (sqSW c r) := notMem_left_of_mem_right hr hz
  by_cases hbot : z ∈ segment ℝ (sqSW c r) (sqSE c r)
  · obtain rfl := eq_sqSE_of_mem_bottom_right hr.le hbot hz
    rw [sqCoord, if_neg htop, if_neg hleft, if_pos hbot, dist_sqSW_sqSE c hr.le, dist_self,
      add_zero]
    ring
  · rw [sqCoord, if_neg htop, if_neg hleft, if_neg hbot]
variable {pieces : List Piece} {points : List Plane}
public def sideEdges (pieces : List Piece) (points : List Plane) (c : Plane) (r : ℝ) (S : Piece) :
    Set Piece := {Q | Q ∈ squareEdges pieces points c r ∧ Q.seg ⊆ S.seg}
theorem coord_mem_segment {y u v : Plane} (i : Fin 2) (h : y ∈ segment ℝ u v) :
    y i ∈ segment ℝ (u i) (v i) := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := h
  exact ⟨p, q, hp, hq, hpq, by rw [Plane.smul_add_apply]; simp [smul_eq_mul]⟩
theorem abs_le_of_mem_frontier {y : Plane} (hy : y ∈ frontier (closedSquare c r)) :
    |y 0 - c 0| ≤ r ∧ |y 1 - c 1| ≤ r := by
  rw [mem_frontier_closedSquare] at hy
  exact ⟨hy ▸ le_max_left _ _, hy ▸ le_max_right _ _⟩
theorem exists_side_of_mem_squareEdges (hr : 0 < r)
    {Q : Piece} (hQ : Q ∈ squareEdges pieces points c r) :
    ∃ S ∈ squarePieces c r, Q ∈ sideEdges pieces points c r S := by
  obtain ⟨hQov, hQfr⟩ := hQ
  have h1 := abs_le_of_mem_frontier (hQfr (left_mem_segment ℝ Q.1 Q.2))
  have h2 := abs_le_of_mem_frontier (hQfr (right_mem_segment ℝ Q.1 Q.2))
  have hmseg : (2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2 ∈ Q.seg :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm0 : ((2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2) 0 = (Q.1 0 + Q.2 0) / 2 := by
    rw [Plane.smul_add_apply]; ring
  have hm1 : ((2⁻¹ : ℝ) • Q.1 + (2⁻¹ : ℝ) • Q.2) 1 = (Q.1 1 + Q.2 1) / 2 := by
    rw [Plane.smul_add_apply]; ring
  have hmax : max |(Q.1 0 + Q.2 0) / 2 - c 0| |(Q.1 1 + Q.2 1) / 2 - c 1| = r := by
    have := mem_frontier_closedSquare.1 (hQfr hmseg)
    rwa [hm0, hm1] at this
  have key : ∀ (i : Fin 2) (t : ℝ), Q.1 i = t → Q.2 i = t → ∀ y ∈ Q.seg, y i = t := by
    intro i t hu' hv' y hy
    have hc := coord_mem_segment i (show y ∈ segment ℝ Q.1 Q.2 from hy)
    rw [hu', hv', segment_same, mem_singleton_iff] at hc
    exact hc
  simp only [abs_le] at h1 h2
  rcases max_choice |(Q.1 0 + Q.2 0) / 2 - c 0| |(Q.1 1 + Q.2 1) / 2 - c 1| with hch | hch <;>
      rw [hch] at hmax <;> rcases (abs_eq hr.le).1 hmax with heq | heq
  ·
    have e₁ : Q.1 0 = c 0 + r := by linarith [h1.1.2, h2.1.2]
    have e₂ : Q.2 0 = c 0 + r := by linarith [h1.1.2, h2.1.2]
    exact ⟨(sqSE c r, sqNE c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_right hr.le).2 ⟨key 0 (c 0 + r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).2⟩⟩
  ·
    have e₁ : Q.1 0 = c 0 - r := by linarith [h1.1.1, h2.1.1]
    have e₂ : Q.2 0 = c 0 - r := by linarith [h1.1.1, h2.1.1]
    exact ⟨(sqNW c r, sqSW c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_left hr.le).2 ⟨key 0 (c 0 - r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).2⟩⟩
  ·
    have e₁ : Q.1 1 = c 1 + r := by linarith [h1.2.2, h2.2.2]
    have e₂ : Q.2 1 = c 1 + r := by linarith [h1.2.2, h2.2.2]
    exact ⟨(sqNE c r, sqNW c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_top hr.le).2 ⟨key 1 (c 1 + r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).1⟩⟩
  ·
    have e₁ : Q.1 1 = c 1 - r := by linarith [h1.2.1, h2.2.1]
    have e₂ : Q.2 1 = c 1 - r := by linarith [h1.2.1, h2.2.1]
    exact ⟨(sqSW c r, sqSE c r), by simp [squarePieces], ⟨hQov, hQfr⟩, fun y hy =>
      (mem_seg_bottom hr.le).2 ⟨key 1 (c 1 - r) e₁ e₂ y hy,
        (abs_le_of_mem_frontier (hQfr hy)).1⟩⟩
theorem mem_vertexSet_squareGraph_iff {y : Plane} :
    y ∈ V(squareGraph pieces points c r) ↔
      ∃ Q ∈ squareEdges pieces points c r, y = Q.1 ∨ y = Q.2 := Iff.rfl
theorem mem_edgeSet_squareGraph_iff {Q : Piece} :
    Q ∈ E(squareGraph pieces points c r) ↔ Q ∈ squareEdges pieces points c r := Iff.rfl
theorem inc_of_mem_squareEdges {Q : Piece} {y : Plane}
    (hQ : Q ∈ squareEdges pieces points c r) (hy : y = Q.1 ∨ y = Q.2) :
    (squareGraph pieces points c r).Inc Q y := by
  rcases hy with rfl | rfl
  exacts [⟨Q.2, hQ, Or.inl ⟨rfl, rfl⟩⟩, ⟨Q.1, hQ, Or.inr ⟨rfl, rfl⟩⟩]
theorem isLink_of_mem_squareEdges {Q : Piece} (hQ : Q ∈ squareEdges pieces points c r) :
    (squareGraph pieces points c r).IsLink Q Q.1 Q.2 := ⟨hQ, Or.inl ⟨rfl, rfl⟩⟩
theorem side_subset_frontier (hr : 0 ≤ r) {S : Piece} (hS : S ∈ squarePieces c r) :
    S.seg ⊆ frontier (closedSquare c r) := by
  rw [← cover_squarePieces c hr]
  exact fun y hy => Set.mem_iUnion₂.2 ⟨S, hS, hy⟩
public def insideEdges (pieces : List Piece) (points : List Plane) (P₀ : Piece) : Set Piece :=
  {Q | Q ∈ overlayPieces pieces points ∧ Q.seg ⊆ P₀.seg}
theorem isPieceChain_insideEdges (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) {P₀ : Piece}
    (hP₀ : P₀ ∈ pieces) : IsPieceChain P₀.1 P₀.2 P₀.1 (insideEdges pieces points P₀) where
  finite := (overlayPieces pieces points).finite_toSet.subset fun _ h => h.1
  nondeg := fun Q hQ => overlayPieces_nondeg points hnd Q hQ.1
  sub := fun Q hQ => hQ.2
  memP := left_mem_segment ℝ P₀.1 P₀.2
  ends := fun Q hQ z hz Q' hQ' =>
    overlayPieces_avoids hnd z (overlayPieces_ends_cut hEnds Q hQ.1 z hz) Q' hQ'.1
  disj := fun Q hQ Q' hQ' hne x hx =>
    overlayPieces_disjoint_interiors hnd hEnds hMeets hQ.1 hQ'.1 hne hx
  cover := by
    intro x hx _
    obtain ⟨Q, hQ, hxQ, hQsub⟩ := exists_overlayPiece_mem_subset (points := points) hP₀ hx
    exact ⟨Q, ⟨hQ, hQsub⟩, hxQ⟩
theorem exists_incWalk_insideEdges (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) {P₀ : Piece}
    (hP₀ : P₀ ∈ pieces) (hP₀nd : P₀.Nondeg) :
    ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ insideEdges pieces points P₀) ∧
      (overlayGraph pieces points).IsIncWalk (fun z => dist P₀.1 z) P₀.1 W P₀.2 := by
  obtain ⟨Q, hQ, hend, -⟩ := exists_overlayPiece_end_subset (points := points) hnd
    (hEnds P₀ hP₀ P₀.2 (Or.inr rfl)) hP₀ (right_mem_segment ℝ P₀.1 P₀.2)
  exact exists_incWalk_of_chain (G := overlayGraph pieces points) hP₀nd ⟨Q, hQ, hend⟩
    _ P₀.1 _ rfl
    (isPieceChain_insideEdges hnd hEnds hMeets hP₀) fun R hR => ⟨hR.1, Or.inl ⟨rfl, rfl⟩⟩
theorem sideEdges_eq_insideEdges (hr : 0 ≤ r) {S : Piece} (hS : S ∈ squarePieces c r) :
    sideEdges pieces points c r S = insideEdges pieces points S := by
  ext Q
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, h.2.trans (side_subset_frontier hr hS)⟩, h.2⟩⟩
theorem isPieceChain_sideEdges (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {S : Piece} (hS : S ∈ squarePieces c r) :
    IsPieceChain S.1 S.2 S.1 (sideEdges pieces points c r S) :=
  sideEdges_eq_insideEdges (pieces := pieces) (points := points) hr.le hS ▸
    isPieceChain_insideEdges hnd hEnds hMeets (hsub S hS)
theorem corner_mem_vertexSet (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hr : 0 < r) (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {S : Piece}
    (hS : S ∈ squarePieces c r) : S.2 ∈ V(squareGraph pieces points c r) :=
  mem_vertexSet_squareGraph hnd hr.le hsub (hEnds S (hsub S hS) S.2 (Or.inr rfl))
    (side_subset_frontier hr.le hS (right_mem_segment ℝ S.1 S.2))
theorem exists_side_walk (hnd : ∀ P ∈ pieces, P.Nondeg) (hEnds : EndsAreCut pieces points)
    (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) {u v : Plane}
    (hS : (u, v) ∈ squarePieces c r) :
    ∃ W : List Piece, (∀ Q, Q ∈ W ↔ Q ∈ sideEdges pieces points c r (u, v)) ∧
      (squareGraph pieces points c r).IsIncWalk (fun z => dist u z) u W v :=
  exists_incWalk_of_chain (squarePieces_nondeg c hr _ hS)
    (corner_mem_vertexSet hnd hEnds hr hsub hS) _ u _ rfl
    (isPieceChain_sideEdges hnd hEnds hMeets hr hsub hS)
    fun _ hQ => isLink_of_mem_squareEdges hQ.1
theorem walkVertices_squareGraph_subset {u : Plane} {W : List Piece} {T : Set Plane}
    (hu : u ∈ T) (hW : ∀ Q ∈ W, Q.seg ⊆ T) :
    (squareGraph pieces points c r).walkVertices u W ⊆ T := by
  rintro x hx
  rcases Graph.mem_walkVertices_iff.1 hx with rfl | ⟨Q, hQ, y, hy⟩
  · exact hu
  · refine hW Q hQ (mem_seg_of_end ?_)
    rcases hy.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Or.inl rfl, Or.inr rfl]
theorem not_nondeg_of_seg_subset_singleton {Q : Piece} {t : Plane} (h : ∀ y ∈ Q.seg, y = t) :
    ¬ Q.Nondeg := fun hne =>
  hne ((h Q.1 (left_mem_segment ℝ _ _)).trans (h Q.2 (right_mem_segment ℝ _ _)).symm)
theorem sqNW_ne_sqNE (c : Plane) (hr : 0 < r) : sqNW c r ≠ sqNE c r := by
  intro h
  have h0 := congrArg (fun p : Plane => p 0) h
  simp only [sqNW_zero, sqNE_zero] at h0
  linarith
theorem sqSE_ne_sqNE (c : Plane) (hr : 0 < r) : sqSE c r ≠ sqNE c r := by
  intro h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [sqSE_one, sqNE_one] at h1
  linarith
theorem exists_isLongCycle_squareGraph (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    ∃ (e : Piece) (u v : Plane) (D : List Piece) (w : Plane),
      (squareGraph pieces points c r).IsLongCycle e u v D w ∧
        (squareGraph pieces points c r).cycleGraph u e D = squareGraph pieces points c r := by
  set K := squareGraph pieces points c r with hKdef
  have hS₁ : (sqNE c r, sqNW c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₂ : (sqNW c r, sqSW c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₃ : (sqSW c r, sqSE c r) ∈ squarePieces c r := by simp [squarePieces]
  have hS₄ : (sqSE c r, sqNE c r) ∈ squarePieces c r := by simp [squarePieces]
  obtain ⟨W₁, hm₁, hw₁⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₁
  obtain ⟨W₂, hm₂, hw₂⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₂
  obtain ⟨W₃, hm₃, hw₃⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₃
  obtain ⟨W₄, hm₄, hw₄⟩ := exists_side_walk hnd hEnds hMeets hr hsub hS₄
  have hv₁ : K.walkVertices (sqNE c r) W₁ ⊆ segment ℝ (sqNE c r) (sqNW c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₁ Q).1 hQ).2
  have hv₂ : K.walkVertices (sqNW c r) W₂ ⊆ segment ℝ (sqNW c r) (sqSW c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₂ Q).1 hQ).2
  have hv₃ : K.walkVertices (sqSW c r) W₃ ⊆ segment ℝ (sqSW c r) (sqSE c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ => ((hm₃ Q).1 hQ).2
  have hc₁ : K.IsIncWalk (sqCoord c r) (sqNE c r) W₁ (sqNW c r) :=
    hw₁.congr_walkVertices fun x hx => (sqCoord_top (hv₁ hx)).symm
  have hc₂ : K.IsIncWalk (sqCoord c r) (sqNW c r) W₂ (sqSW c r) :=
    (hw₂.const_add (2 * r)).congr_walkVertices fun x hx => (sqCoord_left hr.le (hv₂ hx)).symm
  have hc₃ : K.IsIncWalk (sqCoord c r) (sqSW c r) W₃ (sqSE c r) :=
    (hw₃.const_add (4 * r)).congr_walkVertices fun x hx => (sqCoord_bottom hr (hv₃ hx)).symm
  obtain ⟨W₄', e, z, hW₄eq, hw₄', hlinke, hlte⟩ :=
    (hw₄.const_add (6 * r)).split_last (sqSE_ne_sqNE c hr)
  have hv₄ : K.walkVertices (sqSE c r) W₄' ⊆ segment ℝ (sqSE c r) (sqNE c r) :=
    walkVertices_squareGraph_subset (left_mem_segment ℝ _ _) fun Q hQ =>
      ((hm₄ Q).1 (by rw [hW₄eq]; exact List.mem_append_left _ hQ)).2
  have hzright : z ∈ segment ℝ (sqSE c r) (sqNE c r) :=
    hv₄ hw₄'.isWalk.target_mem_walkVertices
  have hne₄ : ∀ x ∈ K.walkVertices (sqSE c r) W₄', x ≠ sqNE c r := by
    intro x hx hxeq
    have h1 := hw₄'.le_target x hx
    rw [hxeq] at h1
    exact absurd hlte (not_lt.2 h1)
  have hzne : z ≠ sqNE c r := hne₄ z hw₄'.isWalk.target_mem_walkVertices
  have hc₄ : K.IsIncWalk (sqCoord c r) (sqSE c r) W₄' z :=
    hw₄'.congr_walkVertices fun x hx => (sqCoord_right hr (hv₄ hx) (hne₄ x hx)).symm
  set D : List Piece := W₁ ++ W₂ ++ W₃ ++ W₄' with hDdef
  have hD : K.IsIncWalk (sqCoord c r) (sqNE c r) D z := ((hc₁.append hc₂).append hc₃).append hc₄
  have hin₁ : ∀ Q ∈ W₁, Q ∈ D := fun Q h => by
    rw [hDdef]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have hin₂ : ∀ Q ∈ W₂, Q ∈ D := fun Q h => by
    rw [hDdef]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have hin₃ : ∀ Q ∈ W₃, Q ∈ D := fun Q h => by
    rw [hDdef]; exact List.mem_append_left _ (List.mem_append_right _ h)
  have hin₄ : ∀ Q ∈ W₄', Q ∈ D := fun Q h => by
    rw [hDdef]; exact List.mem_append_right _ h
  have heE₄ : e ∈ sideEdges pieces points c r (sqSE c r, sqNE c r) :=
    (hm₄ e).1 (by rw [hW₄eq]; simp)
  have hendeg : e.Nondeg := overlayPieces_nondeg points hnd e heE₄.1.1
  have henotD : e ∉ D := by
    rw [hDdef]
    simp only [List.mem_append, not_or]
    refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · exact not_nondeg_of_seg_subset_singleton (t := sqNE c r) (fun y hy =>
        eq_sqNE_of_mem_top_right hr.le (((hm₁ e).1 h).2 hy) (heE₄.2 hy)) hendeg
    · exact notMem_left_of_mem_right hr (heE₄.2 (left_mem_segment ℝ e.1 e.2))
        (((hm₂ e).1 h).2 (left_mem_segment ℝ e.1 e.2))
    · exact not_nondeg_of_seg_subset_singleton (t := sqSE c r) (fun y hy =>
        eq_sqSE_of_mem_bottom_right hr.le (((hm₃ e).1 h).2 hy) (heE₄.2 hy)) hendeg
    · have hnodup : W₄.Nodup := hw₄.isPath.nodup
      rw [hW₄eq] at hnodup
      exact (List.nodup_append.1 hnodup).2.2 e h e (by simp) rfl
  have hcyc : K.IsCycleThrough e (sqNE c r) z D := ⟨hlinke.symm, hD.isPath, henotD⟩
  have hNWmem : sqNW c r ∈ K.walkVertices (sqNE c r) D :=
    Graph.walkVertices_mono hin₁ hc₁.isWalk.target_mem_walkVertices
  have hNWnez : sqNW c r ≠ z := by
    intro h
    have h1 : sqCoord c r (sqNW c r) = 2 * r := by
      rw [sqCoord_top (right_mem_segment ℝ _ _), dist_sqNE_sqNW c hr.le]
    have h2 : sqCoord c r z = 6 * r + dist (sqSE c r) z := sqCoord_right hr hzright hzne
    rw [h, h2] at h1
    have := dist_nonneg (x := sqSE c r) (y := z)
    linarith
  refine ⟨e, sqNE c r, z, D, sqNW c r, ⟨hcyc, hNWmem, sqNW_ne_sqNE c hr, hNWnez⟩, ?_⟩
  have hEsub : ∀ Q ∈ squareEdges pieces points c r, Q ∈ D ++ [e] := by
    intro Q hQ
    obtain ⟨S, hS, hQS⟩ := exists_side_of_mem_squareEdges hr hQ
    simp only [squarePieces, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (hin₁ Q ((hm₁ Q).2 hQS))
    · exact List.mem_append_left _ (hin₂ Q ((hm₂ Q).2 hQS))
    · exact List.mem_append_left _ (hin₃ Q ((hm₃ Q).2 hQS))
    · have hQ₄ : Q ∈ W₄ := (hm₄ Q).2 hQS
      rw [hW₄eq] at hQ₄
      rcases List.mem_append.1 hQ₄ with h | h
      · exact List.mem_append_left _ (hin₄ Q h)
      · exact List.mem_append_right _ h
  have hVsub : V(K) ⊆ K.walkVertices (sqNE c r) D := by
    rintro y ⟨Q, hQ, hy⟩
    rcases List.mem_append.1 (hEsub Q hQ) with h | h
    · exact Graph.mem_walkVertices_of_mem_covered ⟨Q, h, inc_of_mem_squareEdges hQ hy⟩
    · rw [List.mem_singleton] at h
      subst h
      have hyz : y = z ∨ y = sqNE c r := by
        rcases hlinke.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hy with rfl | rfl
        exacts [Or.inl h₁.symm, Or.inr h₂.symm, Or.inr h₂.symm, Or.inl h₁.symm]
      rcases hyz with rfl | rfl
      exacts [hD.isWalk.target_mem_walkVertices, Graph.mem_walkVertices_self]
  refine le_antisymm hcyc.cycleGraph_le ⟨?_, ?_⟩
  · rw [hcyc.cycleGraph_vertexSet]
    exact hVsub
  · intro Q x y hlink
    simp only [Graph.cycleGraph, Graph.pathGraphOf_isLink]
    refine ⟨hEsub Q hlink.1, hlink, ?_, ?_⟩ <;> rw [hcyc.walkVertices_round]
    exacts [hVsub hlink.left_mem, hVsub hlink.right_mem]
theorem squareGraph_isTwoConnected (hnd : ∀ P ∈ pieces, P.Nondeg)
    (hEnds : EndsAreCut pieces points) (hMeets : MeetsAreCut pieces points) (hr : 0 < r)
    (hsub : ∀ P ∈ squarePieces c r, P ∈ pieces) :
    (squareGraph pieces points c r).IsTwoConnected := by
  obtain ⟨e, u, v, D, w, hlong, heq⟩ :=
    exists_isLongCycle_squareGraph hnd hEnds hMeets hr hsub
  exact heq ▸ hlong.isTwoConnected
theorem squaresTwoConnected : SquaresTwoConnected :=
  fun _ _ hnd hEnds hMeets _ _ hr hsub =>
    squareGraph_isTwoConnected hnd hEnds hMeets hr hsub
end Schoenflies
end


-- === MOD: Schoenflies.JordanClosed ===
section
open Set
namespace Schoenflies
theorem arc_complement {A : Set Plane} (hA : IsArc A) : IsConnected Aᶜ :=
  isConnected_compl_arc hA squaresTwoConnected
theorem arc_complement_poly {A : Set Plane} (hA : IsArc A) {u w : Plane}
    (huw : u ≠ w) (hu : u ∉ A) (hw : w ∉ A) :
    ∃ P : Set Plane, IsPolygonal P ∧ IsArcBetween P u w ∧ P ⊆ Aᶜ :=
  exists_simple_poly_compl_arc hA squaresTwoConnected huw hu hw
theorem jordan_curve_theorem {C : Set Plane} (hC : IsJordanCurve C) : IsSeparating C :=
  hC.isSeparating fun _ hA => arc_complement hA
theorem crosscut_theorem {C P A₁ A₂ : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      inside (A₁ ∪ P) ≠ inside (A₂ ∪ P) ∧
      (∀ z ∈ inside (A₁ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P)) ∧
      (∀ z ∈ inside (A₂ ∪ P), connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      (∀ z ∈ inside C \ P, connectedComponentIn (inside C \ P) z = inside (A₁ ∪ P) ∨
        connectedComponentIn (inside C \ P) z = inside (A₂ ∪ P)) ∧
      closure (inside (A₁ ∪ P)) ∩ C = A₁ ∧ closure (inside (A₂ ∪ P)) ∩ C = A₂ :=
  general_crosscut' (fun _ hS => jordan_curve_theorem hS) h hcut
end Schoenflies
end


-- === MOD: Schoenflies.BoundaryContinuity ===
section
open Metric Set Schoenflies
open scoped Graph
namespace Graph
variable {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} {C D : Set Plane}
public def Nonboundary (drawing : β → ℝ → Plane) (C : Set Plane) (e : β) : Prop :=
  ¬ edgeArc drawing e ⊆ C
public structure IsStageOn (G : Graph Plane β) (drawing : β → ℝ → Plane) (C D : Set Plane) : Prop where
  isDrawing : IsDrawing G drawing
  polygonal : ∀ ⦃e⦄, e ∈ E(G) → Nonboundary drawing C e →
    Schoenflies.IsPolygonal (edgeArc drawing e)
  disjoint : Disjoint C D
  vertex_mem : ∀ ⦃v⦄, v ∈ V(G) → v ∉ C → v ∈ D
  edge_split : ∀ ⦃e x y⦄, G.IsLink e x y →
    edgeArc drawing e ⊆ C ∨ edgeArc drawing e \ {x, y} ⊆ D
  isConnected_diff : IsConnected (pointSet G drawing \ C)
namespace IsStageOn
theorem notMem_of_mem_curve (h : IsStageOn G drawing C D) {z : Plane} (hz : z ∈ C) : z ∉ D :=
  fun hD => (h.disjoint.ne_of_mem hz hD) rfl
theorem notMem_curve (h : IsStageOn G drawing C D) {z : Plane} (hz : z ∈ D) : z ∉ C :=
  fun hzC => h.notMem_of_mem_curve hzC hz
theorem pointSet_diff_subset (h : IsStageOn G drawing C D) :
    pointSet G drawing \ C ⊆ D := by
  rintro p ⟨hp, hpC⟩
  rcases hp with hv | hp
  · exact h.vertex_mem hv hpC
  · obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
    obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet he
    rcases h.edge_split hl with hsub | hsub
    · exact absurd (hsub hpe) hpC
    ·
      by_cases hpxy : p ∈ ({x, y} : Set Plane)
      · rcases hpxy with rfl | rfl
        · exact h.vertex_mem hl.left_mem hpC
        · exact h.vertex_mem hl.right_mem hpC
      · exact hsub ⟨hpe, hpxy⟩
theorem edgeArc_inter_curve (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) (hnb : Nonboundary drawing C e) :
    edgeArc drawing e ∩ C ⊆ {x, y} := by
  rcases h.edge_split hl with hsub | hsub
  · exact absurd hsub hnb
  · rintro p ⟨hpe, hpC⟩
    by_contra hp
    exact h.notMem_of_mem_curve hpC (hsub ⟨hpe, hp⟩)
theorem left_mem_edgeArc (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) : x ∈ edgeArc drawing e :=
  (h.isDrawing.edge_isArcBetween hl).left_mem
theorem right_mem_edgeArc (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) : y ∈ edgeArc drawing e :=
  (h.isDrawing.edge_isArcBetween hl).right_mem
theorem edgeArc_subset_of_ends (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) (hnb : Nonboundary drawing C e) (hx : x ∈ D) (hy : y ∈ D) :
    edgeArc drawing e ⊆ D := by
  intro p hp
  by_cases hpxy : p ∈ ({x, y} : Set Plane)
  · simp only [mem_insert_iff, mem_singleton_iff] at hpxy
    rcases hpxy with rfl | rfl
    · exact hx
    · exact hy
  · rcases h.edge_split hl with hc | hd
    · exact absurd hc hnb
    · exact hd ⟨hp, hpxy⟩
theorem diff_subset_edgeArc [G.Finite] (h : IsStageOn G drawing C D)
    {e : β} {x y : Plane} (hl : G.IsLink e x y) (hnb : Nonboundary drawing C e)
    (hx : x ∈ C) (hy : y ∈ C) : pointSet G drawing \ C ⊆ edgeArc drawing e := by
  classical
  set R : Set Plane := V(G) ∪ ⋃ f ∈ {f | f ∈ E(G) ∧ f ≠ e}, edgeArc drawing f with hRdef
  have hRclosed : IsClosed R := by
    refine (Graph.finite_vertexSet (G := G)).isCompact.isClosed.union ?_
    refine (Set.Finite.isCompact_biUnion ?_
      fun f hf => h.isDrawing.isCompact_edgeArc hf.1).isClosed
    exact (Graph.finite_edgeSet (G := G)).subset fun f hf => hf.1
  have hcover : pointSet G drawing ⊆ edgeArc drawing e ∪ R := by
    rintro p (hv | hp)
    · exact Or.inr (Or.inl hv)
    · obtain ⟨f, hf, hpf⟩ := mem_iUnion₂.1 hp
      by_cases hfe : f = e
      · exact Or.inl (hfe ▸ hpf)
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨f, ⟨hf, hfe⟩, hpf⟩))
  have hmeet : (pointSet G drawing \ C) ∩ (edgeArc drawing e ∩ R) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨⟨-, hpC⟩, hpe, hpR⟩
    have hpV : p ∈ V(G) := by
      rcases hpR with hv | hp
      · exact hv
      · obtain ⟨f, ⟨hf, hfe⟩, hpf⟩ := mem_iUnion₂.1 hp
        exact h.isDrawing.arcs_meet_at_vertex hl.edge_mem hf (Ne.symm hfe) hpe hpf
    rcases h.isDrawing.vertex_mem_edgeArc hl hpV hpe with h1 | h1
    · exact hpC (h1 ▸ hx)
    · exact hpC (h1 ▸ hy)
  intro p hp
  by_contra hpe
  have hne1 : ((pointSet G drawing \ C) ∩ edgeArc drawing e).Nonempty := by
    obtain ⟨z, hze, hzC⟩ := not_subset.1 hnb
    exact ⟨z, ⟨edgeArc_subset_pointSet hl.edge_mem hze, hzC⟩, hze⟩
  have hne2 : ((pointSet G drawing \ C) ∩ R).Nonempty :=
    ⟨p, hp, (hcover hp.1).resolve_left hpe⟩
  have hcon := isPreconnected_closed_iff.1 h.isConnected_diff.2 _ _
    (h.isDrawing.isCompact_edgeArc hl.edge_mem).isClosed hRclosed
    (fun z hz => hcover hz.1) hne1 hne2
  rw [hmeet] at hcon
  exact hcon.ne_empty rfl
theorem isLink_of_ends_mem [G.Finite] (h : IsStageOn G drawing C D)
    {e : β} {x y : Plane} (hl : G.IsLink e x y) (hnb : Nonboundary drawing C e)
    (hx : x ∈ C) (hy : y ∈ C) {a b : Plane} (hab : a ≠ b)
    (ha : ∃ f, G.Inc f a ∧ Nonboundary drawing C f)
    (hb : ∃ f, G.Inc f b ∧ Nonboundary drawing C f) : G.IsLink e a b := by
  have hsub := h.diff_subset_edgeArc hl hnb hx hy
  have key : ∀ f, f ∈ E(G) → Nonboundary drawing C f → f = e := by
    intro f hfE hf
    obtain ⟨z, hzf, hzC⟩ := not_subset.1 hf
    have hze : z ∈ edgeArc drawing e :=
      hsub ⟨edgeArc_subset_pointSet hfE hzf, hzC⟩
    by_contra hfe
    have hzV : z ∈ V(G) :=
      h.isDrawing.arcs_meet_at_vertex hl.edge_mem hfE (Ne.symm hfe) hze hzf
    rcases h.isDrawing.vertex_mem_edgeArc hl hzV hze with h1 | h1
    · exact hzC (h1 ▸ hx)
    · exact hzC (h1 ▸ hy)
  obtain ⟨fa, hfa, hfanb⟩ := ha
  obtain ⟨fb, hfb, hfbnb⟩ := hb
  have hia : G.Inc e a := key fa hfa.edge_mem hfanb ▸ hfa
  have hib : G.Inc e b := key fb hfb.edge_mem hfbnb ▸ hfb
  have h1 := hia.eq_or_eq_of_isLink hl
  have h2 := hib.eq_or_eq_of_isLink hl
  rw [hl.isLink_iff]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hab
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact absurd (h1.trans h2.symm) hab
end IsStageOn
public def interiorPart (G : Graph Plane β) (drawing : β → ℝ → Plane) (D : Set Plane) : Set Plane :=
  (V(G) ∩ D) ∪ ⋃ e ∈ {e | e ∈ E(G) ∧ edgeArc drawing e ⊆ D}, edgeArc drawing e
theorem interiorPart_subset : interiorPart G drawing D ⊆ D := by
  rintro p (⟨-, hp⟩ | hp)
  · exact hp
  · obtain ⟨e, ⟨-, hsub⟩, hpe⟩ := mem_iUnion₂.1 hp
    exact hsub hpe
theorem interiorPart_subset_pointSet : interiorPart G drawing D ⊆ pointSet G drawing := by
  rintro p (⟨hp, -⟩ | hp)
  · exact Or.inl hp
  · obtain ⟨e, ⟨heE, -⟩, hpe⟩ := mem_iUnion₂.1 hp
    exact edgeArc_subset_pointSet heE hpe
theorem isClosed_interiorPart [G.Finite] (h : IsDrawing G drawing) :
    IsClosed (interiorPart G drawing D) := by
  refine ((Graph.finite_vertexSet (G := G)).inter_of_left D).isCompact.isClosed.union ?_
  refine (Set.Finite.isCompact_biUnion ?_ fun e he => h.isCompact_edgeArc he.1).isClosed
  exact (Graph.finite_edgeSet (G := G)).subset fun e he => he.1
public def attachEdges (G : Graph Plane β) (drawing : β → ℝ → Plane) (S : Set Plane) : Set Plane :=
  S ∪ ⋃ e ∈ {e | e ∈ E(G) ∧ (edgeArc drawing e ∩ S).Nonempty}, edgeArc drawing e
theorem subset_attachEdges {S : Set Plane} : S ⊆ attachEdges G drawing S := subset_union_left
theorem isClosed_attachEdges [G.Finite] (h : IsDrawing G drawing) {S : Set Plane}
    (hS : IsClosed S) : IsClosed (attachEdges G drawing S) := by
  refine hS.union ?_
  refine (Set.Finite.isCompact_biUnion ?_ fun e he => h.isCompact_edgeArc he.1).isClosed
  exact (Graph.finite_edgeSet (G := G)).subset fun e he => he.1
namespace IsStageOn
variable (hcase : ∀ ⦃e : β⦄ ⦃x y : Plane⦄, G.IsLink e x y → Nonboundary drawing C e →
  x ∈ C → y ∉ C)
theorem edgeArc_inter_interiorPart (h : IsStageOn G drawing C D) {e : β} {x y : Plane}
    (hl : G.IsLink e x y) (hx : x ∈ C) :
    edgeArc drawing e ∩ interiorPart G drawing D ⊆ {y} := by
  rintro p ⟨hpe, hpL⟩
  have hpD : p ∈ D := interiorPart_subset hpL
  have hpV : p ∈ V(G) := by
    rcases hpL with ⟨hv, -⟩ | hp
    · exact hv
    · obtain ⟨f, ⟨hfE, hfD⟩, hpf⟩ := mem_iUnion₂.1 hp
      by_cases hfe : f = e
      ·
        exact absurd (hfD (hfe ▸ h.left_mem_edgeArc hl)) (h.notMem_of_mem_curve hx)
      · exact h.isDrawing.arcs_meet_at_vertex hl.edge_mem hfE (Ne.symm hfe) hpe hpf
  rcases h.isDrawing.vertex_mem_edgeArc hl hpV hpe with h1 | h1
  · exact absurd (h1 ▸ hpD) (h.notMem_of_mem_curve hx)
  · exact h1
theorem edgeArc_inter_interiorPart_subset (h : IsStageOn G drawing C D)
    {S S' : Set Plane} (hSc : IsClosed S) (hS'c : IsClosed S')
    (hunion : S ∪ S' = interiorPart G drawing D) (hinter : S ∩ S' = ∅)
    {e : β} (heE : e ∈ E(G)) (hmeet : (edgeArc drawing e ∩ S).Nonempty) :
    edgeArc drawing e ∩ interiorPart G drawing D ⊆ S := by
  obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet heE
  obtain ⟨z, hze, hzS⟩ := hmeet
  have hzL : z ∈ interiorPart G drawing D := hunion ▸ Or.inl hzS
  have hzD : z ∈ D := interiorPart_subset hzL
  have hnb : Nonboundary drawing C e := fun hsub => h.notMem_of_mem_curve (hsub hze) hzD
  by_cases hxC : x ∈ C
  ·
    have hy := h.edgeArc_inter_interiorPart hl hxC
    intro p hp
    rw [show p = y from hy hp, ← show z = y from hy ⟨hze, hzL⟩]
    exact hzS
  · by_cases hyC : y ∈ C
    ·
      have hx := h.edgeArc_inter_interiorPart hl.symm hyC
      intro p hp
      rw [show p = x from hx hp, ← show z = x from hx ⟨hze, hzL⟩]
      exact hzS
    ·
      have hxD : x ∈ D := h.vertex_mem hl.left_mem hxC
      have hyD : y ∈ D := h.vertex_mem hl.right_mem hyC
      have heD : edgeArc drawing e ⊆ D := h.edgeArc_subset_of_ends hl hnb hxD hyD
      have heL : edgeArc drawing e ⊆ interiorPart G drawing D :=
        fun p hp => Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, heD⟩, hp⟩)
      have hconn : IsPreconnected (edgeArc drawing e) :=
        ((h.isDrawing.edge_isArcBetween hl).isArc.isConnected).2
      have hsub : edgeArc drawing e ⊆ S := by
        by_contra hcon
        obtain ⟨w, hwe, hwS⟩ := not_subset.1 hcon
        have hwS' : w ∈ S' := by
          have := heL hwe
          rw [← hunion] at this
          exact this.resolve_left hwS
        have := isPreconnected_closed_iff.1 hconn S S' hSc hS'c
          (fun p hp => by rw [← hunion] at heL; exact heL hp) ⟨z, hze, hzS⟩ ⟨w, hwe, hwS'⟩
        obtain ⟨v, -, hv⟩ := this
        rw [hinter] at hv
        exact hv
      exact fun p hp => hsub hp.1
include hcase in
theorem isPreconnected_interiorPart [G.Finite] (h : IsStageOn G drawing C D) :
    IsPreconnected (interiorPart G drawing D) := by
  classical
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hmt hmt'
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  set S : Set Plane := interiorPart G drawing D ∩ t with hSdef
  set S' : Set Plane := interiorPart G drawing D ∩ t' with hS'def
  have hSc : IsClosed S := (isClosed_interiorPart h.isDrawing).inter ht
  have hS'c : IsClosed S' := (isClosed_interiorPart h.isDrawing).inter ht'
  have hunion : S ∪ S' = interiorPart G drawing D := by
    refine subset_antisymm (fun p hp => hp.elim (fun h' => h'.1) (fun h' => h'.1)) ?_
    intro p hp
    rcases hcov hp with h' | h'
    · exact Or.inl ⟨hp, h'⟩
    · exact Or.inr ⟨hp, h'⟩
  have hinter : S ∩ S' = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨⟨hp, hpt⟩, -, hpt'⟩
    rw [eq_empty_iff_forall_notMem] at hempty
    exact hempty p ⟨hp, hpt, hpt'⟩
  have hSsub : S ⊆ interiorPart G drawing D := fun p hp => hp.1
  have hS'sub : S' ⊆ interiorPart G drawing D := fun p hp => hp.1
  have hsel : ∀ R R' : Set Plane, IsClosed R → IsClosed R' → R ∪ R' = interiorPart G drawing D →
      R ∩ R' = ∅ → ∀ e ∈ E(G), (edgeArc drawing e ∩ R).Nonempty →
      edgeArc drawing e ∩ interiorPart G drawing D ⊆ R :=
    fun R R' hR hR' hu hi e he hm =>
      h.edgeArc_inter_interiorPart_subset hR hR' hu hi he hm
  have hSsel := hsel S S' hSc hS'c hunion hinter
  have hS'sel := hsel S' S hS'c hSc (by rw [union_comm]; exact hunion)
    (by rw [inter_comm]; exact hinter)
  have hcovX : pointSet G drawing \ C ⊆
      attachEdges G drawing S ∪ attachEdges G drawing S' := by
    rintro p hp
    have hpD : p ∈ D := h.pointSet_diff_subset hp
    rcases hp.1 with hv | hpe
    · have : p ∈ interiorPart G drawing D := Or.inl ⟨hv, hpD⟩
      rw [← hunion] at this
      exact this.elim (fun h' => Or.inl (subset_attachEdges h'))
        (fun h' => Or.inr (subset_attachEdges h'))
    · obtain ⟨e, heE, hpe⟩ := mem_iUnion₂.1 hpe
      obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet heE
      have hnb : Nonboundary drawing C e := fun hsub => h.notMem_of_mem_curve (hsub hpe) hpD
      have hend : ∃ w, w ∈ edgeArc drawing e ∧ w ∈ interiorPart G drawing D := by
        by_cases hxC : x ∈ C
        · have hyC : y ∉ C := hcase hl hnb hxC
          exact ⟨y, h.right_mem_edgeArc hl, Or.inl ⟨hl.right_mem, h.vertex_mem hl.right_mem hyC⟩⟩
        · exact ⟨x, h.left_mem_edgeArc hl, Or.inl ⟨hl.left_mem, h.vertex_mem hl.left_mem hxC⟩⟩
      obtain ⟨w, hwe, hwL⟩ := hend
      rw [← hunion] at hwL
      rcases hwL with hwS | hwS
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, ⟨w, hwe, hwS⟩⟩, hpe⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, ⟨w, hwe, hwS⟩⟩, hpe⟩))
  have hdisjX : (pointSet G drawing \ C) ∩
      (attachEdges G drawing S ∩ attachEdges G drawing S') = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp, hpT, hpT'⟩
    have hpD : p ∈ D := h.pointSet_diff_subset hp
    have hkey : ∀ R R' : Set Plane, R ⊆ interiorPart G drawing D →
        (∀ e ∈ E(G), (edgeArc drawing e ∩ R).Nonempty →
          edgeArc drawing e ∩ interiorPart G drawing D ⊆ R) →
        p ∈ attachEdges G drawing R → p ∈ attachEdges G drawing R' →
        p ∈ interiorPart G drawing D → p ∈ R := by
      rintro R R' hRsub hRsel (hpR | hpR) - hpL
      · exact hpR
      · obtain ⟨e, ⟨heE, hme⟩, hpe⟩ := mem_iUnion₂.1 hpR
        exact hRsel e heE hme ⟨hpe, hpL⟩
    have hpL : p ∈ interiorPart G drawing D := by
      rcases hpT with hpS | hpe
      · exact hSsub hpS
      · obtain ⟨e, ⟨heE, hme⟩, hpe⟩ := mem_iUnion₂.1 hpe
        rcases hpT' with hpS' | hpe'
        · exact hS'sub hpS'
        · obtain ⟨f, ⟨hfE, hmf⟩, hpf⟩ := mem_iUnion₂.1 hpe'
          by_cases hef : e = f
          ·
            obtain ⟨v, hve, hvS⟩ := hme
            have hvL : v ∈ interiorPart G drawing D := hSsub hvS
            have := hS'sel f hfE hmf ⟨hef ▸ hve, hvL⟩
            rw [eq_empty_iff_forall_notMem] at hinter
            exact absurd ⟨hvS, this⟩ (hinter v)
          · have : p ∈ V(G) := h.isDrawing.arcs_meet_at_vertex heE hfE hef hpe hpf
            exact Or.inl ⟨this, hpD⟩
    have h1 := hkey S S' hSsub hSsel hpT hpT' hpL
    have h2 := hkey S' S hS'sub hS'sel hpT' hpT hpL
    rw [eq_empty_iff_forall_notMem] at hinter
    exact hinter p ⟨h1, h2⟩
  obtain ⟨p, hpL, hpt⟩ := hmt
  obtain ⟨q, hqL, hqt'⟩ := hmt'
  have hne1 : ((pointSet G drawing \ C) ∩ attachEdges G drawing S).Nonempty :=
    ⟨p, ⟨interiorPart_subset_pointSet hpL, h.notMem_curve (interiorPart_subset hpL)⟩,
      subset_attachEdges ⟨hpL, hpt⟩⟩
  have hne2 : ((pointSet G drawing \ C) ∩ attachEdges G drawing S').Nonempty :=
    ⟨q, ⟨interiorPart_subset_pointSet hqL, h.notMem_curve (interiorPart_subset hqL)⟩,
      subset_attachEdges ⟨hqL, hqt'⟩⟩
  have hcon := isPreconnected_closed_iff.1 h.isConnected_diff.2 _ _
    (isClosed_attachEdges h.isDrawing hSc) (isClosed_attachEdges h.isDrawing hS'c)
    hcovX hne1 hne2
  rw [hdisjX] at hcon
  exact hcon.ne_empty rfl
theorem exists_crosscut [G.Finite] (h : IsStageOn G drawing C D) {a b : Plane}
    (hab : a ≠ b) (haC : a ∈ C) (hbC : b ∈ C)
    (ha : ∃ e, G.Inc e a ∧ Nonboundary drawing C e)
    (hb : ∃ e, G.Inc e b ∧ Nonboundary drawing C e) :
    ∃ P ⊆ pointSet G drawing, IsPolygonal P ∧ IsArcBetween P a b ∧
      P ∩ C = {a, b} ∧ P \ {a, b} ⊆ D := by
  classical
  by_cases hbig : ∃ (e : β) (x y : Plane),
      G.IsLink e x y ∧ Nonboundary drawing C e ∧ x ∈ C ∧ y ∈ C
  ·
    obtain ⟨e, x, y, hl, hnb, hx, hy⟩ := hbig
    have hlab : G.IsLink e a b := h.isLink_of_ends_mem hl hnb hx hy hab ha hb
    refine ⟨edgeArc drawing e, edgeArc_subset_pointSet hlab.edge_mem,
      h.polygonal hlab.edge_mem hnb, h.isDrawing.edge_isArcBetween hlab, ?_, ?_⟩
    · refine subset_antisymm (h.edgeArc_inter_curve hlab hnb) ?_
      rintro p (rfl | rfl)
      · exact ⟨h.left_mem_edgeArc hlab, haC⟩
      · exact ⟨h.right_mem_edgeArc hlab, hbC⟩
    · rcases h.edge_split hlab with hc | hd
      · exact absurd hc hnb
      · exact hd
  ·
    have hcase : ∀ ⦃e : β⦄ ⦃x y : Plane⦄, G.IsLink e x y → Nonboundary drawing C e →
        x ∈ C → y ∉ C := fun e x y hl hnb hx hy => hbig ⟨e, x, y, hl, hnb, hx, hy⟩
    obtain ⟨ea, ⟨ya, hla⟩, hanb⟩ := ha
    obtain ⟨eb, ⟨yb, hlb⟩, hbnb⟩ := hb
    have hyaD : ya ∈ D := h.vertex_mem hla.right_mem (hcase hla hanb haC)
    have hybD : yb ∈ D := h.vertex_mem hlb.right_mem (hcase hlb hbnb hbC)
    have hyaL : ya ∈ interiorPart G drawing D := Or.inl ⟨hla.right_mem, hyaD⟩
    have hybL : yb ∈ interiorPart G drawing D := Or.inl ⟨hlb.right_mem, hybD⟩
    have hLconn : IsConnected (interiorPart G drawing D) :=
      ⟨⟨ya, hyaL⟩, h.isPreconnected_interiorPart hcase⟩
    set EE : Set β := {e | e ∈ E(G) ∧ (edgeArc drawing e ⊆ D ∨ e = ea ∨ e = eb)} with hEEdef
    set Y : Set Plane := (V(G) ∩ D) ∪ ⋃ e ∈ EE, edgeArc drawing e with hYdef
    have hbi : (⋃ i ∈ (Sum.inl '' (V(G) ∩ D) ∪ Sum.inr '' EE : Set (Plane ⊕ β)),
        Sum.elim (fun v : Plane => ({v} : Set Plane)) (edgeArc drawing) i) = Y := by
      rw [hYdef, biUnion_union, biUnion_image, biUnion_image]
      simp only [Sum.elim_inl, Sum.elim_inr, biUnion_of_singleton]
    have hYeq : Y = (interiorPart G drawing D ∪ edgeArc drawing ea) ∪ edgeArc drawing eb := by
      refine subset_antisymm ?_ ?_
      · rintro p (hp | hp)
        · exact Or.inl (Or.inl (Or.inl hp))
        · obtain ⟨e, ⟨heE, hcond⟩, hpe⟩ := mem_iUnion₂.1 hp
          rcases hcond with hD | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, hD⟩, hpe⟩)))
          · exact Or.inl (Or.inr hpe)
          · exact Or.inr hpe
      · rintro p ((hp | hp) | hp)
        · rcases hp with hp | hp
          · exact Or.inl hp
          · obtain ⟨e, ⟨heE, hD⟩, hpe⟩ := mem_iUnion₂.1 hp
            exact Or.inr (mem_iUnion₂.2 ⟨e, ⟨heE, Or.inl hD⟩, hpe⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨ea, ⟨hla.edge_mem, Or.inr (Or.inl rfl)⟩, hp⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨eb, ⟨hlb.edge_mem, Or.inr (Or.inr rfl)⟩, hp⟩)
    have hYconn : IsPreconnected Y := by
      rw [hYeq]
      refine (IsConnected.union ⟨yb, Or.inl hybL, h.right_mem_edgeArc hlb⟩
        (IsConnected.union ⟨ya, hyaL, h.right_mem_edgeArc hla⟩ hLconn
          (h.isDrawing.edge_isArcBetween hla).isArc.isConnected)
        (h.isDrawing.edge_isArcBetween hlb).isArc.isConnected).2
    have hYpoint : Y ⊆ pointSet G drawing := by
      rintro p (⟨hp, -⟩ | hp)
      · exact Or.inl hp
      · obtain ⟨e, ⟨heE, -⟩, hpe⟩ := mem_iUnion₂.1 hp
        exact edgeArc_subset_pointSet heE hpe
    have haY : a ∈ Y := hYeq ▸ Or.inl (Or.inr (h.left_mem_edgeArc hla))
    have hbY : b ∈ Y := hYeq ▸ Or.inr (h.left_mem_edgeArc hlb)
    have hYcurve : Y ∩ C ⊆ {a, b} := by
      rintro p ⟨hpY, hpC⟩
      rw [hYeq] at hpY
      rcases hpY with (hp | hp) | hp
      · exact absurd hpC (h.notMem_curve (interiorPart_subset hp))
      · rcases h.edgeArc_inter_curve hla hanb ⟨hp, hpC⟩ with h1 | h1
        · exact Or.inl h1
        · exact absurd (h1 ▸ hpC) (h.notMem_curve hyaD)
      · rcases h.edgeArc_inter_curve hlb hbnb ⟨hp, hpC⟩ with h1 | h1
        · exact Or.inr h1
        · exact absurd (h1 ▸ hpC) (h.notMem_curve hybD)
    have hEEnb : ∀ e ∈ EE, Nonboundary drawing C e := by
      rintro e ⟨heG, hD | rfl | rfl⟩
      · intro hC
        obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet heG
        exact (h.disjoint.ne_of_mem (hC (h.left_mem_edgeArc hl)) (hD (h.left_mem_edgeArc hl))) rfl
      · exact hanb
      · exact hbnb
    have hfin : (Sum.inl '' (V(G) ∩ D) ∪ Sum.inr '' EE : Set (Plane ⊕ β)).Finite :=
      (((Graph.finite_vertexSet (G := G)).inter_of_left D).image _).union
        (((Graph.finite_edgeSet (G := G)).subset fun e he => he.1).image _)
    have hApoly : ∀ i ∈ (Sum.inl '' (V(G) ∩ D) ∪ Sum.inr '' EE : Set (Plane ⊕ β)),
        IsPolygonal (Sum.elim (fun v : Plane => ({v} : Set Plane)) (edgeArc drawing) i) := by
      rintro (v | e) hi
      · exact ⟨[v], rfl⟩
      · have he : e ∈ EE := by
          rcases hi with ⟨w, -, hw⟩ | ⟨w, hw, hw'⟩
          · exact absurd hw (by simp)
          · exact (Sum.inr_injective hw') ▸ hw
        exact h.polygonal he.1 (hEEnb e he)
    obtain ⟨P, hPsub, hPpoly, hParc, hPcut, hPD⟩ :=
      exists_crosscut_arc_of_biUnion_finite (ι := Plane ⊕ β)
        (s := Sum.inl '' (V(G) ∩ D) ∪ Sum.inr '' EE)
        (A := Sum.elim (fun v : Plane => ({v} : Set Plane)) (edgeArc drawing))
        (D := D) hfin hApoly (by rw [hbi]; exact hYconn) hab haC hbC
        (by rw [hbi]; exact haY) (by rw [hbi]; exact hbY)
        (by rw [hbi]; exact hYcurve)
        (by rw [hbi]; exact fun p hp => h.pointSet_diff_subset ⟨hYpoint hp.1, hp.2⟩)
    rw [hbi] at hPsub
    exact ⟨P, hPsub.trans hYpoint, hPpoly, hParc, hPcut, hPD⟩
end IsStageOn
end Graph
end


-- === MOD: Schoenflies.Endgame ===
section
open Bornology Metric Set
namespace Schoenflies
theorem exists_isHomeoOn_of_homeomorph {S T : Set Plane} (e : ↥S ≃ₜ ↥T) :
    ∃ f g : Plane → Plane, IsHomeoOn f g S T ∧ ∀ (z : Plane) (hz : z ∈ S),
      f z = (e ⟨z, hz⟩ : Plane) := by
  classical
  refine ⟨fun z => if hz : z ∈ S then (e ⟨z, hz⟩ : Plane) else z,
    fun w => if hw : w ∈ T then (e.symm ⟨w, hw⟩ : Plane) else w,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun z hz => dif_pos hz⟩
  · exact fun z hz => by simp only [dif_pos hz]; exact (e ⟨z, hz⟩).2
  · exact fun w hw => by simp only [dif_pos hw]; exact (e.symm ⟨w, hw⟩).2
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : (S.domRestrict fun z => if hz : z ∈ S then (e ⟨z, hz⟩ : Plane) else z) =
        fun z : ↥S => (e z : Plane) := by
      funext z
      simp only [Set.domRestrict_apply, dif_pos z.2]
    rw [heq]
    exact continuous_subtype_val.comp e.continuous
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : (T.domRestrict fun w => if hw : w ∈ T then (e.symm ⟨w, hw⟩ : Plane) else w) =
        fun w : ↥T => (e.symm w : Plane) := by
      funext w
      simp only [Set.domRestrict_apply, dif_pos w.2]
    rw [heq]
    exact continuous_subtype_val.comp e.symm.continuous
  · intro z hz
    simp only [dif_pos hz, dif_pos (e ⟨z, hz⟩).2]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
  · intro w hw
    simp only [dif_pos hw, dif_pos (e.symm ⟨w, hw⟩).2]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
namespace IsHomeoOn
variable {f g : Plane → Plane} {S T : Set Plane}
public noncomputable def homeomorphOfUniv (h : IsHomeoOn f g univ univ) : Plane ≃ₜ Plane where
  toFun := f
  invFun := g
  left_inv z := h.invOn.1 (mem_univ z)
  right_inv z := h.invOn.2 (mem_univ z)
  continuous_toFun := continuousOn_univ.1 h.continuousOn
  continuous_invFun := continuousOn_univ.1 h.continuousOn_inv
@[simp] theorem homeomorphOfUniv_apply (h : IsHomeoOn f g univ univ) (z : Plane) :
    h.homeomorphOfUniv z = f z := rfl
theorem image_inv_eq (h : IsHomeoOn f g S T) {A A' : Set Plane} (hA : A ⊆ S)
    (hA' : f '' A = A') : g '' A' = A := by
  rw [← hA', Set.image_image]
  exact (Set.EqOn.image_eq (fun z hz => h.invOn.1 (hA hz))).trans (Set.image_id A)
end IsHomeoOn
theorem image_eq_diff_of_bijOn_union {F : Plane → Plane} {A B T A' : Set Plane}
    (hF : BijOn F (A ∪ B) T) (hA : F '' A = A') (hdisj : Disjoint A B) :
    F '' B = T \ A' := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨z, hzB, rfl⟩
    refine ⟨hF.mapsTo (Or.inr hzB), fun hy => ?_⟩
    rw [← hA] at hy
    obtain ⟨w, hwA, hw⟩ := hy
    exact Set.disjoint_left.1 hdisj hwA (hF.injOn (Or.inl hwA) (Or.inr hzB) hw ▸ hzB)
  · rintro y ⟨hyT, hyA'⟩
    obtain ⟨z, hz, rfl⟩ := hF.surjOn hyT
    have hzB : z ∈ B := hz.resolve_left fun hzA => hyA' (by rw [← hA]; exact ⟨z, hzA, rfl⟩)
    exact ⟨z, hzB, rfl⟩
open Classical in
public noncomputable def paste (S : Set Plane) (f₁ f₂ : Plane → Plane) : Plane → Plane :=
  fun z => if z ∈ S then f₁ z else f₂ z
theorem paste_of_mem {S : Set Plane} {f₁ f₂ : Plane → Plane} {z : Plane} (hz : z ∈ S) :
    paste S f₁ f₂ z = f₁ z := by
  classical exact if_pos hz
theorem paste_of_notMem {S : Set Plane} {f₁ f₂ : Plane → Plane} {z : Plane} (hz : z ∉ S) :
    paste S f₁ f₂ z = f₂ z := by
  classical exact if_neg hz
theorem closedSquare_sdiff_modelCurve :
    Plane.closedSquare 0 1 \ modelCurve = Plane.openSquare 0 1 := by
  rw [modelCurve_eq_frontier, Plane.frontier_closedSquare]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 h2
  · intro h
    have h' : Plane.supDist z 0 < 1 := h
    exact ⟨h'.le, ne_of_lt h'⟩
theorem Plane.IsSquareMover.isHomeoOn {c : Plane} {r : ℝ} {M N : Plane → Plane}
    (h : Plane.IsSquareMover c r M N) :
    IsHomeoOn M N (Plane.closedSquare c r) (Plane.closedSquare c r) where
  mapsTo := h.mapsTo
  mapsTo_inv := h.mapsTo_inv
  continuousOn := h.continuousOn
  continuousOn_inv := h.continuousOn_inv
  invOn := h.invOn
public def SquareExtension : Prop :=
  ∀ (C : Set Plane) (u v : Plane → Plane), IsJordanCurve C → IsHomeoOn u v C modelCurve →
    ∃ F G : Plane → Plane,
      IsHomeoOn F G (C ∪ inside C) (Plane.closedSquare 0 1) ∧ EqOn F u C
variable {C C' : Set Plane}
theorem disjoint_curve_inside (C : Set Plane) : Disjoint C (inside C) :=
  Set.disjoint_left.2 fun _ hzC hz => hz.1 hzC
theorem disjoint_curve_outside (C : Set Plane) : Disjoint C (outside C) :=
  Set.disjoint_left.2 fun _ hzC hz => hz.1 hzC
theorem union_inside_sdiff (C : Set Plane) : (C ∪ inside C) \ C = inside C :=
  Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.1 (disjoint_curve_inside C)).le
theorem union_outside_sdiff (C : Set Plane) : (C ∪ outside C) \ C = outside C :=
  Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.1 (disjoint_curve_outside C)).le
theorem image_inside_eq {F G f : Plane → Plane}
    (hF : IsHomeoOn F G (C ∪ inside C) (C' ∪ inside C')) (hf : EqOn F f C) (hfC : f '' C = C') :
    F '' inside C = inside C' := by
  have hFC : F '' C = C' := (Set.EqOn.image_eq hf).trans hfC
  have := image_eq_diff_of_bijOn_union hF.bijOn hFC (disjoint_curve_inside C)
  rwa [union_inside_sdiff] at this
theorem image_outside_eq {F G f : Plane → Plane}
    (hF : IsHomeoOn F G (C ∪ outside C) (C' ∪ outside C')) (hf : EqOn F f C)
    (hfC : f '' C = C') : F '' outside C = outside C' := by
  have hFC : F '' C = C' := (Set.EqOn.image_eq hf).trans hfC
  have := image_eq_diff_of_bijOn_union hF.bijOn hFC (disjoint_curve_outside C)
  rwa [union_outside_sdiff] at this
theorem square_reduction (hsq : SquareExtension) {f g : Plane → Plane} (hC : IsJordanCurve C)
    (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G (C ∪ inside C) (C' ∪ inside C') ∧ EqOn F f C := by
  obtain ⟨e⟩ := hC'.homeomorph_modelCurve
  obtain ⟨h, k, hhk, -⟩ := exists_isHomeoOn_of_homeomorph e
  obtain ⟨Φ, Φ', hΦ, hΦeq⟩ := hsq C (h ∘ f) (g ∘ k) hC (hfg.comp hhk)
  obtain ⟨Ψ, Ψ', hΨ, hΨeq⟩ := hsq C' h k hC' hhk
  refine ⟨Ψ' ∘ Φ, Φ' ∘ Ψ, hΦ.comp hΨ.symm, fun z hz => ?_⟩
  have h1 : f z ∈ C' := hfg.mapsTo hz
  change Ψ' (Φ z) = f z
  rw [hΦeq hz]
  change Ψ' (h (f z)) = f z
  rw [← hΨeq h1]
  exact hΨ.invOn.1 (Set.mem_union_left _ h1)
theorem closed_interior_extension (hsq : SquareExtension) {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G (C ∪ inside C) (C' ∪ inside C') ∧ EqOn F f C :=
  square_reduction hsq hC hC' hfg
theorem pointed_extension (hsq : SquareExtension) : PointedInteriorExtension := by
  intro C C' f g a b hC hC' hfg ha hb
  obtain ⟨Φ, Φ', hΦ, hΦeq⟩ := square_reduction hsq hC hC' hfg
  obtain ⟨e⟩ := hC'.homeomorph_modelCurve
  obtain ⟨h, k, hhk, -⟩ := exists_isHomeoOn_of_homeomorph e
  obtain ⟨Θ, Θ', hΘ, hΘeq⟩ := hsq C' h k hC' hhk
  have hΘC : Θ '' C' = modelCurve := (Set.EqOn.image_eq hΘeq).trans hhk.image_eq
  have hΘin : Θ '' inside C' = Plane.openSquare 0 1 := by
    rw [← closedSquare_sdiff_modelCurve]
    exact image_eq_diff_of_bijOn_union hΘ.bijOn hΘC (disjoint_curve_inside C')
  have hΦin : Φ '' inside C = inside C' := image_inside_eq hΦ hΦeq hfg.image_eq
  have haΦ : Φ a ∈ inside C' := by rw [← hΦin]; exact ⟨a, ha, rfl⟩
  have hx : Θ (Φ a) ∈ Plane.openSquare 0 1 := by rw [← hΘin]; exact ⟨Φ a, haΦ, rfl⟩
  have hy : Θ b ∈ Plane.openSquare 0 1 := by rw [← hΘin]; exact ⟨b, hb, rfl⟩
  obtain ⟨M, N, hM, hMx, -⟩ := Plane.exists_squareMover hx hy
  refine ⟨_, _, ((hΦ.comp hΘ).comp hM.isHomeoOn).comp hΘ.symm, fun z hz => ?_, ?_⟩
  · have h1 : f z ∈ C' := hfg.mapsTo hz
    change Θ' (M (Θ (Φ z))) = f z
    rw [hΦeq hz]
    have h2 : Θ (f z) ∈ frontier (Plane.closedSquare 0 1) := by
      rw [← modelCurve_eq_frontier, ← hΘC]
      exact ⟨f z, h1, rfl⟩
    rw [hM.eqOn_frontier h2]
    exact hΘ.invOn.1 (Set.mem_union_left _ h1)
  · change Θ' (M (Θ (Φ a))) = b
    rw [hMx]
    exact hΘ.invOn.1 (Set.mem_union_right _ hb)
theorem exterior_extension_of_squareExtension (hsq : SquareExtension) {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G (C ∪ outside C) (C' ∪ outside C') ∧ EqOn F f C :=
  exterior_extension (fun _ hA => arc_complement hA) (pointed_extension hsq) hC hC' hfg
theorem isClosed_union_inside (hC : IsSeparating C) : IsClosed (C ∪ inside C) := by
  rw [Set.union_comm, ← (IsRegionOf.inside C).closure_eq hC]
  exact isClosed_closure
theorem isClosed_union_outside (hC : IsSeparating C) : IsClosed (C ∪ outside C) := by
  rw [Set.union_comm, ← (IsRegionOf.outside C).closure_eq hC]
  exact isClosed_closure
theorem union_inside_union_outside (C : Set Plane) :
    (C ∪ inside C) ∪ (C ∪ outside C) = univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  by_cases hz : z ∈ C
  · exact Or.inl (Or.inl hz)
  · have hz' : z ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hz
    exact hz'.imp Or.inr Or.inr
theorem mem_outside_of_notMem_union_inside {z : Plane} (hz : z ∉ C ∪ inside C) :
    z ∈ outside C := by
  have hzC : z ∉ C := fun h => hz (Or.inl h)
  have : z ∈ inside C ∪ outside C := by rw [inside_union_outside]; exact hzC
  exact this.resolve_left fun h => hz (Or.inr h)
theorem jordan_schoenflies_of_squareExtension (hsq : SquareExtension)
    {f g : Plane → Plane} (hC : IsJordanCurve C)
    (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F G : Plane → Plane, IsHomeoOn F G univ univ ∧ EqOn F f C := by
  have hsC : IsSeparating C := jordan_curve_theorem hC
  have hsC' : IsSeparating C' := jordan_curve_theorem hC'
  obtain ⟨Fi, Gi, hFi, hFieq⟩ := closed_interior_extension hsq hC hC' hfg
  obtain ⟨Fe, Ge, hFe, hFeeq⟩ := exterior_extension_of_squareExtension hsq hC hC' hfg
  have hFiin : Fi '' inside C = inside C' := image_inside_eq hFi hFieq hfg.image_eq
  have hFeout : Fe '' outside C = outside C' := image_outside_eq hFe hFeeq hfg.image_eq
  have hGiin : Gi '' inside C' = inside C := hFi.image_inv_eq Set.subset_union_right hFiin
  have hGeout : Ge '' outside C' = outside C := hFe.image_inv_eq Set.subset_union_right hFeout
  have hGieq : EqOn Gi g C' := by
    intro w hw
    have hgw : g w ∈ C := hfg.mapsTo_inv hw
    have hFw : Fi (g w) = w := by rw [hFieq hgw]; exact hfg.invOn.2 hw
    calc Gi w = Gi (Fi (g w)) := by rw [hFw]
      _ = g w := hFi.invOn.1 (Set.mem_union_left _ hgw)
  have hGeeq : EqOn Ge g C' := by
    intro w hw
    have hgw : g w ∈ C := hfg.mapsTo_inv hw
    have hFw : Fe (g w) = w := by rw [hFeeq hgw]; exact hfg.invOn.2 hw
    calc Ge w = Ge (Fe (g w)) := by rw [hFw]
      _ = g w := hFe.invOn.1 (Set.mem_union_left _ hgw)
  have hFint : EqOn (paste (C ∪ inside C) Fi Fe) Fi (C ∪ inside C) := fun _ hz => paste_of_mem hz
  have hFext : EqOn (paste (C ∪ inside C) Fi Fe) Fe (C ∪ outside C) := by
    rintro z (hzC | hzout)
    · rw [paste_of_mem (Set.mem_union_left _ hzC), hFieq hzC, hFeeq hzC]
    · refine paste_of_notMem fun hz => ?_
      exact Set.disjoint_left.1 disjoint_inside_outside
        (hz.resolve_left fun h => Set.disjoint_left.1 (disjoint_curve_outside C) h hzout) hzout
  have hGint : EqOn (paste (C' ∪ inside C') Gi Ge) Gi (C' ∪ inside C') :=
    fun _ hw => paste_of_mem hw
  have hGext : EqOn (paste (C' ∪ inside C') Gi Ge) Ge (C' ∪ outside C') := by
    rintro w (hwC | hwout)
    · rw [paste_of_mem (Set.mem_union_left _ hwC), hGieq hwC, hGeeq hwC]
    · refine paste_of_notMem fun hw => ?_
      exact Set.disjoint_left.1 disjoint_inside_outside
        (hw.resolve_left fun h => Set.disjoint_left.1 (disjoint_curve_outside C') h hwout) hwout
  refine ⟨paste (C ∪ inside C) Fi Fe, paste (C' ∪ inside C') Gi Ge,
    ⟨mapsTo_univ _ _, mapsTo_univ _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    rw [← union_inside_union_outside C]
    exact Plane.continuousOn_union_of_isClosed (isClosed_union_inside hsC)
      (isClosed_union_outside hsC) (hFi.continuousOn.congr hFint)
      (hFe.continuousOn.congr hFext)
  · rw [← union_inside_union_outside C']
    exact Plane.continuousOn_union_of_isClosed (isClosed_union_inside hsC')
      (isClosed_union_outside hsC') (hFi.continuousOn_inv.congr hGint)
      (hFe.continuousOn_inv.congr hGext)
  ·
    intro z _
    by_cases hz : z ∈ C ∪ inside C
    · rw [hFint hz, hGint (hFi.mapsTo hz), hFi.invOn.1 hz]
    · have hzout : z ∈ outside C := mem_outside_of_notMem_union_inside hz
      have hzL : z ∈ C ∪ outside C := Or.inr hzout
      have hFz : Fe z ∈ outside C' := by rw [← hFeout]; exact ⟨z, hzout, rfl⟩
      rw [hFext hzL, hGext (Or.inr hFz), hFe.invOn.1 hzL]
  ·
    intro w _
    by_cases hw : w ∈ C' ∪ inside C'
    · rw [hGint hw, hFint (hFi.mapsTo_inv hw), hFi.invOn.2 hw]
    · have hwout : w ∈ outside C' := mem_outside_of_notMem_union_inside hw
      have hwL : w ∈ C' ∪ outside C' := Or.inr hwout
      have hGw : Ge w ∈ outside C := by rw [← hGeout]; exact ⟨w, hwout, rfl⟩
      rw [hGext hwL, hFext (Or.inr hGw), hFe.invOn.2 hwL]
  · exact fun z hz => (hFint (Set.mem_union_left _ hz)).trans (hFieq hz)
theorem jordan_schoenflies_homeomorph_of_squareExtension (hsq : SquareExtension)
    {f g : Plane → Plane}
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hfg : IsHomeoOn f g C C') :
    ∃ F : Plane ≃ₜ Plane, EqOn F f C := by
  obtain ⟨F, G, hFG, hFeq⟩ := jordan_schoenflies_of_squareExtension hsq hC hC' hfg
  exact ⟨hFG.homeomorphOfUniv, hFeq⟩
theorem jordan_schoenflies_of_homeomorph_of_squareExtension (hsq : SquareExtension)
    (hC : IsJordanCurve C)
    (hC' : IsJordanCurve C') (e : ↥C ≃ₜ ↥C') :
    ∃ F : Plane ≃ₜ Plane, ∀ z : ↥C, F z = e z := by
  obtain ⟨f, g, hfg, hfe⟩ := exists_isHomeoOn_of_homeomorph e
  obtain ⟨F, hF⟩ := jordan_schoenflies_homeomorph_of_squareExtension hsq hC hC' hfg
  exact ⟨F, fun z => (hF z.2).trans (hfe z z.2)⟩
end Schoenflies
end


-- === MOD: Schoenflies.BoundaryContinuity2 ===
section
open Bornology Filter Metric Schoenflies Set Topology
open scoped Graph
namespace Graph
theorem IsStageOn.exists_isCrosscut {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane}
    {C : Set Plane} [G.Finite] (h : IsStageOn G drawing C (Schoenflies.inside C))
    (hC : Schoenflies.IsJordanCurve C) {a b : Plane} (hab : a ≠ b) (haC : a ∈ C) (hbC : b ∈ C)
    (ha : ∃ e, G.Inc e a ∧ Nonboundary drawing C e)
    (hb : ∃ e, G.Inc e b ∧ Nonboundary drawing C e) :
    ∃ P ⊆ pointSet G drawing, Schoenflies.IsCrosscut C P a b := by
  obtain ⟨P, hPsub, hPpoly, hParc, -, hPD⟩ := h.exists_crosscut hab haC hbC ha hb
  exact ⟨P, hPsub, ⟨hC, hParc, hPpoly, haC, hbC, hPD⟩⟩
end Graph
namespace Schoenflies
variable {C 𝒜 A₁ A₂ B₁ B₂ P P' : Set Plane} {u v F F' : Plane → Plane} {a b p r : Plane}
theorem inside_modelCurve : inside modelCurve = Plane.openSquare 0 1 := by
  rw [modelCurve_eq_frontier]
  exact inside_frontier_closedSquare 0 1
theorem isCompact_closedSquare (c : Plane) (r : ℝ) : IsCompact (Plane.closedSquare c r) :=
  Metric.isCompact_of_isClosed_isBounded (Plane.isClosed_closedSquare c r)
    (Plane.isBounded_closedSquare c r)
theorem IsArcBetween.image_of_injOn {A S : Set Plane} {p q : Plane} {f : Plane → Plane}
    (h : IsArcBetween A p q) (hAS : A ⊆ S) (hcont : ContinuousOn f S) (hinj : InjOn f S) :
    IsArcBetween (f '' A) (f p) (f q) := by
  obtain ⟨g, hg, hgi, hgim, hg0, hg1⟩ := h
  have hmem : ∀ t ∈ unitInterval, g t ∈ S := by
    intro t ht
    exact hAS (hgim ▸ mem_image_of_mem g ht)
  refine ⟨f ∘ g, hcont.comp hg hmem, ?_, ?_, by simp [hg0], by simp [hg1]⟩
  · intro s hs t ht hst
    exact hgi hs ht (hinj (hmem s hs) (hmem t ht) hst)
  · rw [← hgim, image_comp]
theorem IsCutPair.image {f : Plane → Plane} (h : IsCutPair C a b A₁ A₂)
    (hcont : ContinuousOn f C) (hinj : InjOn f C) :
    IsCutPair (f '' C) (f a) (f b) (f '' A₁) (f '' A₂) where
  fst := h.fst.image_of_injOn h.fst_subset hcont hinj
  snd := h.snd.image_of_injOn h.snd_subset hcont hinj
  union_eq := by rw [← image_union, h.union_eq]
  inter_eq := by
    rw [← hinj.image_inter h.fst_subset h.snd_subset, h.inter_eq, image_pair]
theorem IsCutPair.image_of_isHomeoOn {T : Set Plane} (h : IsCutPair C a b A₁ A₂)
    (hu : IsHomeoOn u v C T) : IsCutPair T (u a) (u b) (u '' A₁) (u '' A₂) := by
  have h' := h.image hu.continuousOn hu.injOn
  rwa [hu.image_eq] at h'
theorem exists_anchor_mem_arc (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hcut : IsCutPair C a b A₁ A₂) : ∃ c ∈ 𝒜, c ∈ A₁ ∧ c ∉ A₂ := by
  obtain ⟨z, hzA, hz⟩ := not_subset.1 hcut.fst.not_subset_pair
  have hzA2 : z ∉ A₂ := fun h => hz (by rw [← hcut.inter_eq]; exact ⟨hzA, h⟩)
  have hA2closed : IsClosed A₂ := hcut.snd.isArc.isClosed
  obtain ⟨c, hcmem, hc⟩ :=
    mem_closure_iff.1 (hdense (hcut.fst_subset hzA)) _ hA2closed.isOpen_compl hzA2
  have hcC : c ∈ A₁ ∪ A₂ := by rw [hcut.union_eq]; exact hsub hc
  exact ⟨c, hc, hcC.resolve_right hcmem, hcmem⟩
theorem IsCutPair.separates (hB : IsCutPair C p r B₁ B₂) (hA : IsCutPair C a b A₁ A₂)
    (ha' : a ∉ B₂) (hb' : b ∉ B₁) :
    (p ∈ A₁ ∧ r ∈ A₂) ∨ (p ∈ A₂ ∧ r ∈ A₁) := by
  have hpB : p ∈ B₁ ∩ B₂ := by rw [hB.inter_eq]; exact Or.inl rfl
  have hrB : r ∈ B₁ ∩ B₂ := by rw [hB.inter_eq]; exact Or.inr rfl
  have key : ∀ A : Set Plane, IsArcBetween A a b → A ⊆ C → p ∉ A → r ∉ A → False := by
    intro A hAarc hAC hpA hrA
    have hcov : A ⊆ B₂ᶜ ∪ B₁ᶜ := by
      intro z hz
      by_contra hcon
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
      have : z ∈ ({p, r} : Set Plane) := by rw [← hB.inter_eq]; exact ⟨hcon.2, hcon.1⟩
      rcases this with rfl | rfl
      · exact hpA hz
      · exact hrA hz
    have hempty : ∀ z ∈ A, z ∈ B₂ᶜ → z ∉ B₁ᶜ := by
      intro z hz hz2 hz1
      have : z ∈ B₁ ∪ B₂ := by rw [hB.union_eq]; exact hAC hz
      exact this.elim hz1 hz2
    obtain ⟨z, hzA, hz2, hz1⟩ :=
      hAarc.isArc.isConnected.2 _ _ (hB.snd.isArc.isClosed.isOpen_compl)
        (hB.fst.isArc.isClosed.isOpen_compl) hcov ⟨a, hAarc.left_mem, ha'⟩
        ⟨b, hAarc.right_mem, hb'⟩
    exact hempty z hzA hz2 hz1
  have hpne : p ≠ a ∧ p ≠ b := ⟨fun h => ha' (h ▸ hpB.2), fun h => hb' (h ▸ hpB.1)⟩
  have hrne : r ≠ a ∧ r ≠ b := ⟨fun h => ha' (h ▸ hrB.2), fun h => hb' (h ▸ hrB.1)⟩
  have hone : ∀ z : Plane, z ∈ C → z ≠ a → z ≠ b → (z ∈ A₁ ∧ z ∉ A₂) ∨ (z ∈ A₂ ∧ z ∉ A₁) := by
    intro z hzC hza hzb
    have hboth : ¬ (z ∈ A₁ ∧ z ∈ A₂) := by
      intro h
      have : z ∈ ({a, b} : Set Plane) := by rw [← hA.inter_eq]; exact h
      rcases this with h' | h'
      · exact hza h'
      · exact hzb h'
    have : z ∈ A₁ ∪ A₂ := by rw [hA.union_eq]; exact hzC
    rcases this with h | h
    · exact Or.inl ⟨h, fun h' => hboth ⟨h, h'⟩⟩
    · exact Or.inr ⟨h, fun h' => hboth ⟨h', h⟩⟩
  have hpC : p ∈ C := by rw [← hB.union_eq]; exact Or.inl hpB.1
  have hrC : r ∈ C := by rw [← hB.union_eq]; exact Or.inl hrB.1
  rcases hone p hpC hpne.1 hpne.2 with ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩ <;>
    rcases hone r hrC hrne.1 hrne.2 with ⟨hr1, hr2⟩ | ⟨hr2, hr1⟩
  · exact absurd (key A₂ hA.snd hA.snd_subset hp2 hr2) not_false
  · exact Or.inl ⟨hp1, hr2⟩
  · exact Or.inr ⟨hp2, hr1⟩
  · exact absurd (key A₁ hA.fst hA.fst_subset hp1 hr1) not_false
theorem exists_separating_anchors (hC : IsJordanCurve C) (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hp : p ∈ C) (hr : r ∈ C) (hpr : p ≠ r) :
    ∃ a ∈ 𝒜, ∃ b ∈ 𝒜, ∃ A₁ A₂ : Set Plane, a ≠ b ∧ IsCutPair C a b A₁ A₂ ∧
      p ∈ A₁ ∧ p ∉ A₂ ∧ r ∈ A₂ ∧ r ∉ A₁ := by
  obtain ⟨B₁, B₂, hB⟩ := exists_isCutPair hC hp hr hpr
  obtain ⟨a, ha𝒜, haB, haB'⟩ := exists_anchor_mem_arc hsub hdense hB
  obtain ⟨b, hb𝒜, hbB, hbB'⟩ := exists_anchor_mem_arc hsub hdense hB.symm
  have hab : a ≠ b := fun h => haB' (h ▸ hbB)
  obtain ⟨A₁, A₂, hA⟩ := exists_isCutPair hC (hsub ha𝒜) (hsub hb𝒜) hab
  have hpB : p ∈ B₁ ∩ B₂ := by rw [hB.inter_eq]; exact Or.inl rfl
  have hrB : r ∈ B₁ ∩ B₂ := by rw [hB.inter_eq]; exact Or.inr rfl
  have hsplit : ∀ (D₁ D₂ : Set Plane), IsCutPair C a b D₁ D₂ → ∀ z : Plane,
      z ∈ B₁ ∩ B₂ → z ∈ D₁ → z ∉ D₂ := by
    intro D₁ D₂ hD z hz hzD hzD'
    have : z ∈ ({a, b} : Set Plane) := by rw [← hD.inter_eq]; exact ⟨hzD, hzD'⟩
    rcases this with rfl | rfl
    · exact haB' hz.2
    · exact hbB' hz.1
  rcases hB.separates hA haB' hbB' with ⟨hp1, hr2⟩ | ⟨hp2, hr1⟩
  · exact ⟨a, ha𝒜, b, hb𝒜, A₁, A₂, hab, hA, hp1, hsplit A₁ A₂ hA p hpB hp1, hr2,
      hsplit A₂ A₁ hA.symm r hrB hr2⟩
  · exact ⟨a, ha𝒜, b, hb𝒜, A₂, A₁, hab, hA.symm, hp2, hsplit A₂ A₁ hA.symm p hpB hp2, hr1,
      hsplit A₁ A₂ hA r hrB hr1⟩
public def HasAnchorCrosscuts (C 𝒜 : Set Plane) (u F : Plane → Plane) : Prop :=
  ∀ ⦃a b : Plane⦄, a ∈ 𝒜 → b ∈ 𝒜 → a ≠ b → ∃ P P' : Set Plane,
    IsCrosscut C P a b ∧ IsCrosscut modelCurve P' (u a) (u b) ∧
      F '' (P \ {a, b}) = P' \ {u a, u b}
public def HasSpokes (C 𝒜 : Set Plane) (u F : Plane → Plane) : Prop :=
  ∀ c ∈ 𝒜, ∀ ε > 0, ∃ J : Set Plane, J ⊆ inside C ∧ IsPreconnected J ∧ J ⊆ ball c ε ∧
    c ∈ closure J ∧ u c ∈ closure (F '' J)
theorem IsCrosscut.image_of_injOn {C' Sk : Set Plane} {g : Plane → Plane}
    (hP : IsCrosscut C P a b) (hPSk : P ⊆ Sk) (hcont : ContinuousOn g Sk) (hinj : InjOn g Sk)
    (hC' : IsJordanCurve C') (hpoly : IsPolygonal (g '' P)) (ha : g a ∈ C') (hb : g b ∈ C')
    (hint : g '' (P \ {a, b}) ⊆ inside C') : IsCrosscut C' (g '' P) (g a) (g b) := by
  refine ⟨hC', hP.arc.image_of_injOn hPSk hcont hinj, hpoly, ha, hb, ?_⟩
  rintro z ⟨⟨w, hwP, rfl⟩, hz⟩
  refine hint ⟨w, ⟨hwP, ?_⟩, rfl⟩
  rintro (rfl | rfl)
  · exact hz (Or.inl rfl)
  · exact hz (Or.inr rfl)
theorem image_sdiff_eq_of_eqOn {Sk : Set Plane} {g : Plane → Plane} (hPSk : P ⊆ Sk)
    (hinj : InjOn g Sk) (ha : a ∈ P) (hb : b ∈ P) (hFg : EqOn F g (P \ {a, b})) :
    F '' (P \ {a, b}) = g '' P \ {g a, g b} := by
  rw [hFg.image_eq, (hinj.mono hPSk).image_sdiff_subset (pair_subset ha hb), image_pair]
theorem inside_sdiff_crosscut (h : IsCrosscut C P a b) :
    inside C \ P = inside C \ (P \ {a, b}) := by
  refine Set.ext fun z => ⟨fun hz => ⟨hz.1, fun h' => hz.2 h'.1⟩, fun hz => ⟨hz.1, fun h' => ?_⟩⟩
  have hzab : z ∈ ({a, b} : Set Plane) := by
    by_contra hcon
    exact hz.2 ⟨h', hcon⟩
  rcases hzab with rfl | rfl
  · exact inside_subset_compl hz.1 h.left_mem
  · exact inside_subset_compl hz.1 h.right_mem
theorem image_inside_sdiff (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hP : IsCrosscut C P a b) (hP' : IsCrosscut modelCurve P' (u a) (u b))
    (hagree : F '' (P \ {a, b}) = P' \ {u a, u b}) :
    F '' (inside C \ P) = inside modelCurve \ P' := by
  have hFin : F '' inside C = inside modelCurve := by rw [hF.image_eq, inside_modelCurve]
  rw [inside_sdiff_crosscut hP, hF.injOn.image_sdiff_subset hP.sdiff_subset, hagree, hFin,
    ← inside_sdiff_crosscut hP']
theorem image_crosscut_side_subset (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜) (hspoke : HasSpokes C 𝒜 u F)
    (hcut : IsCutPair C a b A₁ A₂) (hP : IsCrosscut C P a b)
    (hP' : IsCrosscut modelCurve P' (u a) (u b)) (hagree : F '' (P \ {a, b}) = P' \ {u a, u b}) :
    F '' inside (A₁ ∪ P) ⊆ inside (u '' A₁ ∪ P') := by
  classical
  have hcut' : IsCutPair modelCurve (u a) (u b) (u '' A₁) (u '' A₂) :=
    hcut.image_of_isHomeoOn hu
  obtain ⟨hsrc1, hsrc2, -, -, -, -, -, -, hsrc9, hsrc10⟩ := crosscut_theorem hP hcut
  obtain ⟨htgt1, htgt2, -, -, -, -, -, -, htgt9, htgt10⟩ := crosscut_theorem hP' hcut'
  have hdiff := image_inside_sdiff hF hP hP' hagree
  have hopenS : ∀ A : Set Plane, IsArcBetween A a b → IsOpen (inside (A ∪ P)) := fun A hA =>
    isOpen_inside (hA.isArc.isCompact.union hP.arc.isArc.isCompact).isClosed
  have hopenT : ∀ A : Set Plane, IsArcBetween A (u a) (u b) → IsOpen (inside (A ∪ P')) :=
    fun A hA => isOpen_inside (hA.isArc.isCompact.union hP'.arc.isArc.isCompact).isClosed
  have hS1 := hopenS A₁ hcut.fst
  have hS2 := hopenS A₂ hcut.snd
  have hT1 := hopenT _ hcut'.fst
  have hT2 := hopenT _ hcut'.snd
  have hW1sub : inside (A₁ ∪ P) ⊆ inside C \ P := by rw [hsrc1]; exact subset_union_left
  have hconn : IsPreconnected (F '' inside (A₁ ∪ P)) := by
    refine IsPreconnected.image ?_ F (hF.continuousOn.mono fun z hz => (hW1sub hz).1)
    exact ((jordan_curve_theorem (hP.isJordanCurve_union hcut)).isConnected_inside).2
  have himsub : F '' inside (A₁ ∪ P) ⊆ inside (u '' A₁ ∪ P') ∪ inside (u '' A₂ ∪ P') := by
    rw [← htgt1, ← hdiff]
    exact image_mono hW1sub
  by_cases hmeet : (F '' inside (A₁ ∪ P) ∩ inside (u '' A₁ ∪ P')).Nonempty
  · exact hconn.subset_left_of_subset_union hT1 hT2 htgt2 himsub hmeet
  rw [not_nonempty_iff_eq_empty] at hmeet
  exfalso
  have hother : F '' inside (A₁ ∪ P) ⊆ inside (u '' A₂ ∪ P') := by
    intro w hw
    refine (himsub hw).resolve_left fun h' => ?_
    exact (eq_empty_iff_forall_notMem.1 hmeet w) ⟨hw, h'⟩
  obtain ⟨c, hc𝒜, hcA1, hcA2⟩ := exists_anchor_mem_arc hsub hdense hcut
  have hcC : c ∈ C := hsub hc𝒜
  have hca : c ≠ a := fun h => hcA2 (h ▸ hcut.snd.left_mem)
  have hcb : c ≠ b := fun h => hcA2 (h ▸ hcut.snd.right_mem)
  have hcP : c ∉ P := by
    intro h
    have : c ∈ ({a, b} : Set Plane) := by rw [← hP.inter_eq]; exact ⟨h, hcC⟩
    rcases this with h' | h'
    · exact hca h'
    · exact hcb h'
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 hP.arc.isArc.isClosed.isOpen_compl c hcP
  obtain ⟨J, hJin, hJconn, hJball, hJc, hJuc⟩ := hspoke c hc𝒜 ε hε
  have hJsub : J ⊆ inside C \ P := fun z hz => ⟨hJin hz, hball (hJball hz)⟩
  have hJcov : J ⊆ inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) := by rw [← hsrc1]; exact hJsub
  have hJ1 : J ⊆ inside (A₁ ∪ P) := by
    by_cases hJ1 : (J ∩ inside (A₁ ∪ P)).Nonempty
    · exact hJconn.subset_left_of_subset_union hS1 hS2 hsrc2 hJcov hJ1
    · rw [not_nonempty_iff_eq_empty] at hJ1
      have hJ2 : J ⊆ inside (A₂ ∪ P) := fun z hz =>
        (hJcov hz).resolve_left fun h' => (eq_empty_iff_forall_notMem.1 hJ1 z) ⟨hz, h'⟩
      have : c ∈ A₂ := by
        rw [← hsrc10]
        exact ⟨closure_mono hJ2 hJc, hcC⟩
      exact absurd this hcA2
  have : u c ∈ u '' A₂ := by
    rw [← htgt10]
    refine ⟨closure_mono (subset_trans (image_mono hJ1) hother) hJuc, hu.mapsTo hcC⟩
  obtain ⟨w, hwA2, hw⟩ := this
  exact hcA2 (hu.injOn (hcut.snd_subset hwA2) hcC hw ▸ hwA2)
theorem crosscut_side_correspondence (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜) (hspoke : HasSpokes C 𝒜 u F)
    (hcut : IsCutPair C a b A₁ A₂) (hP : IsCrosscut C P a b)
    (hP' : IsCrosscut modelCurve P' (u a) (u b)) (hagree : F '' (P \ {a, b}) = P' \ {u a, u b}) :
    F '' inside (A₁ ∪ P) = inside (u '' A₁ ∪ P') ∧
      F '' inside (A₂ ∪ P) = inside (u '' A₂ ∪ P') := by
  have hcut' : IsCutPair modelCurve (u a) (u b) (u '' A₁) (u '' A₂) :=
    hcut.image_of_isHomeoOn hu
  have h1 := image_crosscut_side_subset hu hF hsub hdense hspoke hcut hP hP' hagree
  have h2 := image_crosscut_side_subset hu hF hsub hdense hspoke hcut.symm hP hP' hagree
  obtain ⟨hsrc1, -⟩ := crosscut_theorem hP hcut
  obtain ⟨htgt1, htgt2, -⟩ := crosscut_theorem hP' hcut'
  have hdiff := image_inside_sdiff hF hP hP' hagree
  have hcover : F '' inside (A₁ ∪ P) ∪ F '' inside (A₂ ∪ P) =
      inside (u '' A₁ ∪ P') ∪ inside (u '' A₂ ∪ P') := by
    rw [← image_union, ← hsrc1, hdiff, htgt1]
  constructor
  · refine subset_antisymm h1 fun w hw => ?_
    have : w ∈ F '' inside (A₁ ∪ P) ∪ F '' inside (A₂ ∪ P) := by
      rw [hcover]; exact Or.inl hw
    exact this.resolve_right fun h' => Set.disjoint_left.1 htgt2 hw (h2 h')
  · refine subset_antisymm h2 fun w hw => ?_
    have : w ∈ F '' inside (A₁ ∪ P) ∪ F '' inside (A₂ ∪ P) := by
      rw [hcover]; exact Or.inr hw
    exact this.resolve_left fun h' => Set.disjoint_left.1 htgt2 (h1 h') hw
public noncomputable def extendByBoundary (C : Set Plane) (u F : Plane → Plane) : Plane → Plane :=
  paste C u F
theorem extendByBoundary_of_mem {z : Plane} (hz : z ∈ C) : extendByBoundary C u F z = u z :=
  paste_of_mem hz
theorem extendByBoundary_of_notMem {z : Plane} (hz : z ∉ C) : extendByBoundary C u F z = F z :=
  paste_of_notMem hz
theorem tendsto_nhdsWithin_inside (hC : IsJordanCurve C) (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hcross : HasAnchorCrosscuts C 𝒜 u F) (hspoke : HasSpokes C 𝒜 u F) (hp : p ∈ C) :
    Tendsto F (𝓝[inside C] p) (𝓝 (u p)) := by
  classical
  by_contra hcon
  rw [Filter.tendsto_def] at hcon
  push Not at hcon
  obtain ⟨s, hs, hsnot⟩ := hcon
  obtain ⟨W, hWs, hWopen, hWmem⟩ := _root_.mem_nhds_iff.1 hs
  have hWnot : F ⁻¹' W ∉ 𝓝[inside C] p := fun h =>
    hsnot (mem_of_superset h (preimage_mono hWs))
  set l' : Filter Plane := 𝓝[inside C] p ⊓ 𝓟 (F ⁻¹' Wᶜ) with hl'
  haveI : l'.NeBot := by
    refine ⟨fun h => hWnot ?_⟩
    rw [hl', Filter.inf_principal_eq_bot] at h
    simpa using h
  have hl'in : inside C ∈ l' := mem_inf_of_left self_mem_nhdsWithin
  have hl'W : F ⁻¹' Wᶜ ∈ l' := mem_inf_of_right (mem_principal_self _)
  have hl'p : l' ≤ 𝓝 p := le_trans inf_le_left nhdsWithin_le_nhds
  have hmapK : map F l' ≤ 𝓟 (Plane.closedSquare 0 1) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [hl'in] with z hz using Plane.openSquare_subset_closedSquare 0 1 (hF.mapsTo hz)
  obtain ⟨q, hqK, hqcl⟩ := (isCompact_closedSquare 0 1).exists_clusterPt hmapK
  have hqW : q ∈ Wᶜ := by
    have hle : map F l' ≤ 𝓟 Wᶜ := by rw [le_principal_iff]; exact hl'W
    have := mem_closure_iff_clusterPt.2 (hqcl.mono hle)
    rwa [hWopen.isClosed_compl.closure_eq] at this
  have hqne : q ≠ u p := fun h => hqW (h ▸ hWmem)
  have hqcurve : q ∈ modelCurve := by
    by_contra hq
    have hqopen : q ∈ Plane.openSquare 0 1 := by
      rw [← closedSquare_sdiff_modelCurve]; exact ⟨hqK, hq⟩
    have hmapO : map F l' ≤ 𝓟 (Plane.openSquare 0 1) := by
      rw [le_principal_iff, mem_map]
      filter_upwards [hl'in] with z hz using hF.mapsTo hz
    set m : Filter Plane := 𝓝 q ⊓ map F l' with hm
    haveI : m.NeBot := hqcl
    have hm1 : m ≤ 𝓝[Plane.openSquare 0 1] q :=
      le_inf inf_le_left (le_trans inf_le_right hmapO)
    have h1 : Tendsto F' m (𝓝 (F' q)) := (hF.continuousOn_inv q hqopen).mono_left hm1
    have h2 : Tendsto F' m (𝓝 p) := by
      refine le_trans (map_mono (inf_le_right : m ≤ map F l')) ?_
      rw [Filter.map_map]
      have heq : (F' ∘ F) =ᶠ[l'] id := by
        filter_upwards [hl'in] with z hz using hF.invOn.1 hz
      rw [Filter.map_congr heq, Filter.map_id]
      exact hl'p
    have hpin : p ∈ inside C := tendsto_nhds_unique h1 h2 ▸ hF.mapsTo_inv hqopen
    exact inside_subset_compl hpin hp
  have hrC : v q ∈ C := hu.mapsTo_inv hqcurve
  have hur : u (v q) = q := hu.invOn.2 hqcurve
  have hpr : p ≠ v q := fun h => hqne (by rw [← hur, ← h])
  obtain ⟨a, ha𝒜, b, hb𝒜, A₁, A₂, hab, hcut, hpA1, hpA2, hrA2, hrA1⟩ :=
    exists_separating_anchors hC hsub hdense hp hrC hpr
  obtain ⟨P, P', hP, hP', hagree⟩ := hcross ha𝒜 hb𝒜 hab
  have hcut' : IsCutPair modelCurve (u a) (u b) (u '' A₁) (u '' A₂) :=
    hcut.image_of_isHomeoOn hu
  have hside := image_crosscut_side_subset hu hF hsub hdense hspoke hcut hP hP' hagree
  obtain ⟨hsrc1, -, -, -, -, -, -, -, -, hsrc10⟩ := crosscut_theorem hP hcut
  obtain ⟨-, -, -, -, -, -, -, -, htgt9, -⟩ := crosscut_theorem hP' hcut'
  have hpa : p ≠ a := fun h => hpA2 (h ▸ hcut.snd.left_mem)
  have hpb : p ≠ b := fun h => hpA2 (h ▸ hcut.snd.right_mem)
  have hpP : p ∉ P := by
    intro h
    have : p ∈ ({a, b} : Set Plane) := by rw [← hP.inter_eq]; exact ⟨h, hp⟩
    rcases this with h' | h'
    · exact hpa h'
    · exact hpb h'
  have hpfar : p ∉ closure (inside (A₂ ∪ P)) := fun h => hpA2 (hsrc10 ▸ ⟨h, hp⟩)
  have hV : IsOpen (Pᶜ ∩ (closure (inside (A₂ ∪ P)))ᶜ) :=
    hP.arc.isArc.isClosed.isOpen_compl.inter isClosed_closure.isOpen_compl
  have hnear : inside (A₁ ∪ P) ∈ 𝓝[inside C] p := by
    refine mem_nhdsWithin.2 ⟨_, hV, ⟨hpP, hpfar⟩, ?_⟩
    rintro z ⟨⟨hz1, hz2⟩, hzin⟩
    have : z ∈ inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) := by rw [← hsrc1]; exact ⟨hzin, hz1⟩
    exact this.resolve_right fun h' => hz2 (subset_closure h')
  have hmapW : map F l' ≤ 𝓟 (inside (u '' A₁ ∪ P')) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [mem_inf_of_left hnear] with z hz using hside ⟨z, hz, rfl⟩
  have hqclos : q ∈ closure (inside (u '' A₁ ∪ P')) :=
    mem_closure_iff_clusterPt.2 (hqcl.mono hmapW)
  have hqA1 : q ∈ u '' A₁ := by rw [← htgt9]; exact ⟨hqclos, hqcurve⟩
  obtain ⟨w, hwA1, hw⟩ := hqA1
  have : v q = w := by
    rw [← hw, hu.invOn.1 (hcut.fst_subset hwA1)]
  exact hrA1 (this ▸ hwA1)
theorem boundary_continuity (hC : IsJordanCurve C) (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hcross : HasAnchorCrosscuts C 𝒜 u F) (hspoke : HasSpokes C 𝒜 u F) :
    ContinuousOn (extendByBoundary C u F) (C ∪ inside C) := by
  have heqC : EqOn (extendByBoundary C u F) u C := fun _ hz => extendByBoundary_of_mem hz
  have heqD : EqOn (extendByBoundary C u F) F (inside C) := fun _ hz =>
    extendByBoundary_of_notMem (inside_subset_compl hz)
  intro z hz
  rcases hz with hzC | hzin
  ·
    rw [ContinuousWithinAt, extendByBoundary_of_mem hzC, nhdsWithin_union, Filter.tendsto_sup]
    constructor
    · exact Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heqC).symm
        (hu.continuousOn z hzC)
    · exact Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heqD).symm
        (tendsto_nhdsWithin_inside hC hu hF hsub hdense hcross hspoke hzC)
  ·
    have hopen : IsOpen (inside C) := isOpen_inside hC.isClosed
    have hmem : inside C ∈ 𝓝 z := hopen.mem_nhds hzin
    have hFat : ContinuousAt F z := hF.continuousOn.continuousAt hmem
    exact (hFat.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem heqD)).continuousWithinAt
theorem isHomeoOn_extendByBoundary (hC : IsJordanCurve C) (hu : IsHomeoOn u v C modelCurve)
    (hF : IsHomeoOn F F' (inside C) (Plane.openSquare 0 1))
    (hsub : 𝒜 ⊆ C) (hdense : C ⊆ closure 𝒜)
    (hcross : HasAnchorCrosscuts C 𝒜 u F) (hspoke : HasSpokes C 𝒜 u F) :
    IsHomeoOn (extendByBoundary C u F) (extendByBoundary modelCurve v F')
      (C ∪ inside C) (Plane.closedSquare 0 1) := by
  have hsep : IsSeparating C := jordan_curve_theorem hC
  have hcont : ContinuousOn (extendByBoundary C u F) (C ∪ inside C) :=
    boundary_continuity hC hu hF hsub hdense hcross hspoke
  have hK : IsCompact (C ∪ inside C) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_union_inside hsep)
      (hC.isCompact.isBounded.union hsep.isBounded_inside)
  have hmaps : MapsTo (extendByBoundary C u F) (C ∪ inside C) (Plane.closedSquare 0 1) := by
    rintro z (hz | hz)
    · rw [extendByBoundary_of_mem hz]
      exact modelCurve_subset_closedSquare (hu.mapsTo hz)
    · rw [extendByBoundary_of_notMem (inside_subset_compl hz)]
      exact Plane.openSquare_subset_closedSquare 0 1 (hF.mapsTo hz)
  have hmaps' : MapsTo (extendByBoundary modelCurve v F') (Plane.closedSquare 0 1)
      (C ∪ inside C) := by
    intro w hw
    by_cases hwc : w ∈ modelCurve
    · rw [extendByBoundary_of_mem hwc]
      exact Or.inl (hu.mapsTo_inv hwc)
    · have hwo : w ∈ Plane.openSquare 0 1 := by
        rw [← closedSquare_sdiff_modelCurve]; exact ⟨hw, hwc⟩
      rw [extendByBoundary_of_notMem hwc]
      exact Or.inr (hF.mapsTo_inv hwo)
  have hleft : LeftInvOn (extendByBoundary modelCurve v F') (extendByBoundary C u F)
      (C ∪ inside C) := by
    rintro z (hz | hz)
    · rw [extendByBoundary_of_mem hz, extendByBoundary_of_mem (hu.mapsTo hz)]
      exact hu.invOn.1 hz
    · have hFz : F z ∈ Plane.openSquare 0 1 := hF.mapsTo hz
      have : F z ∉ modelCurve := by
        rw [← inside_modelCurve] at hFz
        exact inside_subset_compl hFz
      rw [extendByBoundary_of_notMem (inside_subset_compl hz),
        extendByBoundary_of_notMem this]
      exact hF.invOn.1 hz
  have hright : RightInvOn (extendByBoundary modelCurve v F') (extendByBoundary C u F)
      (Plane.closedSquare 0 1) := by
    intro w hw
    by_cases hwc : w ∈ modelCurve
    · rw [extendByBoundary_of_mem hwc, extendByBoundary_of_mem (hu.mapsTo_inv hwc)]
      exact hu.invOn.2 hwc
    · have hwo : w ∈ Plane.openSquare 0 1 := by
        rw [← closedSquare_sdiff_modelCurve]; exact ⟨hw, hwc⟩
      have : F' w ∉ C := inside_subset_compl (hF.mapsTo_inv hwo)
      rw [extendByBoundary_of_notMem hwc, extendByBoundary_of_notMem this]
      exact hF.invOn.2 hwo
  refine ⟨hmaps, hmaps', hcont, ?_, hleft, hright⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨extendByBoundary C u F '' (t ∩ (C ∪ inside C)), ?_, ?_⟩
  · exact ((hK.inter_left ht).image_of_continuousOn
      (hcont.mono inter_subset_right)).isClosed
  · ext w
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hwt, hw⟩
      exact ⟨⟨_, ⟨hwt, hmaps' hw⟩, hright hw⟩, hw⟩
    · rintro ⟨⟨z, ⟨hzt, hzK⟩, rfl⟩, hw⟩
      exact ⟨by rw [hleft hzK]; exact hzt, hw⟩
public def HasLimitHomeomorphism : Prop :=
  ∀ (C : Set Plane) (u v : Plane → Plane), IsJordanCurve C → IsHomeoOn u v C modelCurve →
    ∃ (𝒜 : Set Plane) (F F' : Plane → Plane), 𝒜 ⊆ C ∧ C ⊆ closure 𝒜 ∧
      IsHomeoOn F F' (inside C) (Plane.openSquare 0 1) ∧
      HasAnchorCrosscuts C 𝒜 u F ∧ HasSpokes C 𝒜 u F
theorem squareExtension_of_hasLimitHomeomorphism (h : HasLimitHomeomorphism) :
    SquareExtension := by
  intro C u v hC hu
  obtain ⟨𝒜, F, F', hsub, hdense, hF, hcross, hspoke⟩ := h C u v hC hu
  exact ⟨extendByBoundary C u F, extendByBoundary modelCurve v F',
    isHomeoOn_extendByBoundary hC hu hF hsub hdense hcross hspoke,
    fun _ hz => extendByBoundary_of_mem hz⟩
end Schoenflies
end


-- === MOD: Schoenflies.GeneratedStructure ===
section
open Set Schoenflies
open scoped Graph
namespace Schoenflies
variable {γ : Type*}
public def subdivGraph (H : Graph γ γ) (e x y v e₁ e₂ : γ) (hne : e₁ ≠ e₂)
    (h₁ : e₁ ∉ E(H)) (h₂ : e₂ ∉ E(H)) : Graph γ γ where
  vertexSet := V(H) ∪ {z | z = v ∧ H.IsLink e x y}
  edgeSet := (E(H) \ {e}) ∪ {f | (f = e₁ ∨ f = e₂) ∧ H.IsLink e x y}
  IsLink f a b :=
    (H.IsLink f a b ∧ f ≠ e ∧ f ≠ e₁ ∧ f ≠ e₂) ∨
      (f = e₁ ∧ H.IsLink e x y ∧ s(a, b) = s(x, v)) ∨
      (f = e₂ ∧ H.IsLink e x y ∧ s(a, b) = s(v, y))
  isLink_symm _ _ :=
    { symm := by
        rintro a b (⟨hl, hf, hf₁, hf₂⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩)
        · exact Or.inl ⟨hl.symm, hf, hf₁, hf₂⟩
        · exact Or.inr (Or.inl ⟨rfl, hl, Sym2.eq_swap.trans hs⟩)
        · exact Or.inr (Or.inr ⟨rfl, hl, Sym2.eq_swap.trans hs⟩) }
  eq_or_eq_of_isLink_of_isLink := by
    rintro f a b c d h h'
    rcases h with ⟨hl, -, hf₁, hf₂⟩ | ⟨hfe, -, hs⟩ | ⟨hfe, -, hs⟩ <;>
      rcases h' with ⟨hl', -, hg₁, hg₂⟩ | ⟨hge, -, hs'⟩ | ⟨hge, -, hs'⟩
    · exact hl.left_eq_or_eq hl'
    · exact absurd hge hf₁
    · exact absurd hge hf₂
    · exact absurd hfe hg₁
    · have := Sym2.eq_iff.1 (hs.trans hs'.symm); tauto
    · exact absurd (hfe.symm.trans hge) hne
    · exact absurd hfe hg₂
    · exact absurd (hge.symm.trans hfe) hne
    · have := Sym2.eq_iff.1 (hs.trans hs'.symm); tauto
  edge_mem_iff_exists_isLink f := by
    constructor
    · rintro (⟨hf, hfe⟩ | ⟨hf, hl⟩)
      · obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet hf
        exact ⟨a, b, Or.inl ⟨hab, hfe, fun h => h₁ (h ▸ hf), fun h => h₂ (h ▸ hf)⟩⟩
      · rcases hf with rfl | rfl
        · exact ⟨x, v, Or.inr (Or.inl ⟨rfl, hl, rfl⟩)⟩
        · exact ⟨v, y, Or.inr (Or.inr ⟨rfl, hl, rfl⟩)⟩
    · rintro ⟨a, b, (⟨hl, hf, -, -⟩ | ⟨rfl, hl, -⟩ | ⟨rfl, hl, -⟩)⟩
      · exact Or.inl ⟨hl.edge_mem, hf⟩
      · exact Or.inr ⟨Or.inl rfl, hl⟩
      · exact Or.inr ⟨Or.inr rfl, hl⟩
  left_mem_of_isLink := by
    rintro f a b (⟨hl, -, -, -⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩)
    · exact Or.inl hl.left_mem
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl hl.left_mem
      · exact Or.inr ⟨rfl, hl⟩
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr ⟨rfl, hl⟩
      · exact Or.inl hl.right_mem
variable {H K : Graph γ γ} {e x y v e₁ e₂ : γ}
@[simp] theorem subdivGraph_vertexSet {hne h₁ h₂} :
    V(subdivGraph H e x y v e₁ e₂ hne h₁ h₂) = V(H) ∪ {z | z = v ∧ H.IsLink e x y} := rfl
@[simp] theorem subdivGraph_edgeSet {hne h₁ h₂} :
    E(subdivGraph H e x y v e₁ e₂ hne h₁ h₂) =
      (E(H) \ {e}) ∪ {f | (f = e₁ ∨ f = e₂) ∧ H.IsLink e x y} := rfl
theorem subdivGraph_isLink {hne h₁ h₂} {f a b : γ} :
    (subdivGraph H e x y v e₁ e₂ hne h₁ h₂).IsLink f a b ↔
      (H.IsLink f a b ∧ f ≠ e ∧ f ≠ e₁ ∧ f ≠ e₂) ∨
        (f = e₁ ∧ H.IsLink e x y ∧ s(a, b) = s(x, v)) ∨
        (f = e₂ ∧ H.IsLink e x y ∧ s(a, b) = s(v, y)) := Iff.rfl
theorem subdivGraph_mono (hHK : H ≤ K) {hne h₁ h₂ h₁' h₂'} :
    subdivGraph H e x y v e₁ e₂ hne h₁ h₂ ≤ subdivGraph K e x y v e₁ e₂ hne h₁' h₂' where
  vertexSet_mono := by
    rintro z (hz | ⟨rfl, hl⟩)
    · exact Or.inl (hHK.vertexSet_mono hz)
    · exact Or.inr ⟨rfl, hHK.isLink_mono hl⟩
  isLink_mono := by
    rintro f a b (⟨hl, hf, hf₁, hf₂⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩)
    · exact Or.inl ⟨hHK.isLink_mono hl, hf, hf₁, hf₂⟩
    · exact Or.inr (Or.inl ⟨rfl, hHK.isLink_mono hl, hs⟩)
    · exact Or.inr (Or.inr ⟨rfl, hHK.isLink_mono hl, hs⟩)
theorem subdivGraph_eq_self {hne h₁ h₂} (he : e ∉ E(H)) :
    subdivGraph H e x y v e₁ e₂ hne h₁ h₂ = H := by
  have hno : ¬ H.IsLink e x y := fun h => he h.edge_mem
  refine Graph.ext ?_ fun f a b => ?_
  · simp [hno]
  · simp only [subdivGraph_isLink, hno, and_false, false_and, or_false]
    refine ⟨fun hl => hl.1, fun hl => ⟨hl, ?_, ?_, ?_⟩⟩
    exacts [fun h => he (h ▸ hl.edge_mem), fun h => h₁ (h ▸ hl.edge_mem),
      fun h => h₂ (h ▸ hl.edge_mem)]
theorem isLink_of_le_of_mem_edgeSet (hHK : H ≤ K) (he : e ∈ E(H)) (h : K.IsLink e x y) :
    H.IsLink e x y := by
  obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
  rcases (hHK.isLink_mono hab).eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hab, hab.symm]
namespace CellStructure
variable (S : CellStructure γ)
theorem mem_cells_of_mem_vertexSet {z : γ} (h : z ∈ V(S.skel)) : z ∈ S.cells :=
  Or.inl (Or.inl h)
theorem mem_cells_of_mem_edgeSet {z : γ} (h : z ∈ E(S.skel)) : z ∈ S.cells :=
  Or.inl (Or.inr h)
theorem mem_cells_of_mem_faces {z : γ} (h : z ∈ S.faces) : z ∈ S.cells := Or.inr h
theorem vertexSet_ne_edgeSet {z w : γ} (hz : z ∈ V(S.skel)) (hw : w ∈ E(S.skel)) : z ≠ w :=
  fun h => Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet hz (h ▸ hw)
theorem faces_ne_vertexSet {z w : γ} (hz : z ∈ S.faces) (hw : w ∈ V(S.skel)) : z ≠ w :=
  fun h => Set.disjoint_left.1 S.disjoint_faces_vertexSet hz (h ▸ hw)
theorem faces_ne_edgeSet {z w : γ} (hz : z ∈ S.faces) (hw : w ∈ E(S.skel)) : z ≠ w :=
  fun h => Set.disjoint_left.1 S.disjoint_faces_edgeSet hz (h ▸ hw)
public def pathCells (u : γ) (W : List γ) : Set γ := {c | c ∈ W} ∪ S.skel.walkVertices u W
variable {S}
theorem pathCells_subset_cells {u : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    S.pathCells u W ⊆ S.cells := by
  rintro z (hz | hz)
  · exact S.mem_cells_of_mem_edgeSet (h.edge_mem hz)
  · exact S.mem_cells_of_mem_vertexSet (h.walkVertices_subset hz)
public inductive SubstWalk (S : CellStructure γ) (edge left right newEdge₁ newEdge₂ : γ) :
    γ → List γ → List γ → Prop
  | nil (u : γ) : SubstWalk S edge left right newEdge₁ newEdge₂ u [] []
  | forward {W W' : List γ}
      (h : SubstWalk S edge left right newEdge₁ newEdge₂ right W W') :
      SubstWalk S edge left right newEdge₁ newEdge₂ left (edge :: W)
        (newEdge₁ :: newEdge₂ :: W')
  | backward {W W' : List γ}
      (h : SubstWalk S edge left right newEdge₁ newEdge₂ left W W') :
      SubstWalk S edge left right newEdge₁ newEdge₂ right (edge :: W)
        (newEdge₂ :: newEdge₁ :: W')
  | other {u w f : γ} {W W' : List γ} (hl : S.skel.IsLink f u w) (hf : f ≠ edge)
      (h : SubstWalk S edge left right newEdge₁ newEdge₂ w W W') :
      SubstWalk S edge left right newEdge₁ newEdge₂ u (f :: W) (f :: W')
public structure SubdivData (S : CellStructure γ) where
  edge : γ
  left : γ
  right : γ
  newVertex : γ
  newEdge₁ : γ
  newEdge₂ : γ
  isLink : S.skel.IsLink edge left right
  newVertex_notMem : newVertex ∉ S.cells
  newEdge₁_notMem : newEdge₁ ∉ S.cells
  newEdge₂_notMem : newEdge₂ ∉ S.cells
  newVertex_ne₁ : newVertex ≠ newEdge₁
  newVertex_ne₂ : newVertex ≠ newEdge₂
  newEdge_ne : newEdge₁ ≠ newEdge₂
  newBoundary : γ → List γ
  boundary_subst : ∀ ⦃F⦄, F ∈ S.faces → ∃ u,
    S.skel.IsWalk u (S.boundary F) u ∧
      SubstWalk S edge left right newEdge₁ newEdge₂ u (S.boundary F) (newBoundary F)
namespace SubdivData
variable {S : CellStructure γ} (d : S.SubdivData)
public abbrev SubstWalk : γ → List γ → List γ → Prop :=
  CellStructure.SubstWalk S d.edge d.left d.right d.newEdge₁ d.newEdge₂
public def newCells : Set γ := {d.newVertex, d.newEdge₁, d.newEdge₂}
variable {d}
theorem notMem_cells_of_mem_newCells {z : γ} (h : z ∈ d.newCells) : z ∉ S.cells := by
  rcases h with rfl | rfl | rfl
  exacts [d.newVertex_notMem, d.newEdge₁_notMem, d.newEdge₂_notMem]
theorem notMem_newCells_of_mem_cells {z : γ} (h : z ∈ S.cells) : z ∉ d.newCells := fun hz =>
  notMem_cells_of_mem_newCells hz h
variable (d)
theorem edge_mem_edgeSet : d.edge ∈ E(S.skel) := d.isLink.edge_mem
theorem edge_mem_cells : d.edge ∈ S.cells := S.mem_cells_of_mem_edgeSet d.edge_mem_edgeSet
theorem left_mem_cells : d.left ∈ S.cells := S.mem_cells_of_mem_vertexSet d.isLink.left_mem
theorem right_mem_cells : d.right ∈ S.cells := S.mem_cells_of_mem_vertexSet d.isLink.right_mem
theorem newEdge₁_notMem_edgeSet : d.newEdge₁ ∉ E(S.skel) := fun h =>
  d.newEdge₁_notMem (S.mem_cells_of_mem_edgeSet h)
theorem newEdge₂_notMem_edgeSet : d.newEdge₂ ∉ E(S.skel) := fun h =>
  d.newEdge₂_notMem (S.mem_cells_of_mem_edgeSet h)
theorem newEdge₁_notMem_outer : d.newEdge₁ ∉ E(S.outerGraph) := fun h =>
  d.newEdge₁_notMem_edgeSet (S.outerGraph_le.edgeSet_mono h)
theorem newEdge₂_notMem_outer : d.newEdge₂ ∉ E(S.outerGraph) := fun h =>
  d.newEdge₂_notMem_edgeSet (S.outerGraph_le.edgeSet_mono h)
public def skeleton : Graph γ γ :=
  subdivGraph S.skel d.edge d.left d.right d.newVertex d.newEdge₁ d.newEdge₂
    d.newEdge_ne d.newEdge₁_notMem_edgeSet d.newEdge₂_notMem_edgeSet
public def outer : Graph γ γ :=
  subdivGraph S.outerGraph d.edge d.left d.right d.newVertex d.newEdge₁ d.newEdge₂
    d.newEdge_ne d.newEdge₁_notMem_outer d.newEdge₂_notMem_outer
theorem outer_le_skeleton : d.outer ≤ d.skeleton := subdivGraph_mono S.outerGraph_le
@[simp] theorem skeleton_vertexSet : V(d.skeleton) = insert d.newVertex V(S.skel) := by
  ext z
  simp only [skeleton, subdivGraph_vertexSet, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_insert_iff, d.isLink, and_true]
  tauto
@[simp] theorem skeleton_edgeSet :
    E(d.skeleton) = insert d.newEdge₁ (insert d.newEdge₂ (E(S.skel) \ {d.edge})) := by
  ext f
  simp only [skeleton, subdivGraph_edgeSet, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_insert_iff, d.isLink, and_true]
  tauto
theorem skeleton_isLink {f a b : γ} :
    d.skeleton.IsLink f a b ↔
      (S.skel.IsLink f a b ∧ f ≠ d.edge ∧ f ≠ d.newEdge₁ ∧ f ≠ d.newEdge₂) ∨
        (f = d.newEdge₁ ∧ s(a, b) = s(d.left, d.newVertex)) ∨
        (f = d.newEdge₂ ∧ s(a, b) = s(d.newVertex, d.right)) := by
  simp only [skeleton, subdivGraph_isLink, d.isLink, true_and]
theorem outer_eq (he : d.edge ∉ E(S.outerGraph)) : d.outer = S.outerGraph :=
  subdivGraph_eq_self he
theorem outer_isLink (he : d.edge ∈ E(S.outerGraph)) :
    S.outerGraph.IsLink d.edge d.left d.right :=
  isLink_of_le_of_mem_edgeSet S.outerGraph_le he d.isLink
theorem outer_edgeSet_of_mem (he : d.edge ∈ E(S.outerGraph)) :
    E(d.outer) = insert d.newEdge₁ (insert d.newEdge₂ (E(S.outerGraph) \ {d.edge})) := by
  ext f
  simp only [outer, subdivGraph_edgeSet, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_insert_iff, d.outer_isLink he, and_true]
  tauto
public def subRel : γ → γ → Prop := fun σ τ =>
  (σ ∉ d.newCells ∧ τ ∉ d.newCells ∧ σ ≠ d.edge ∧ τ ≠ d.edge ∧ S.sub σ τ) ∨
    (σ = τ ∧ σ ∈ d.newCells) ∨
    (σ = d.newVertex ∧ (τ = d.newEdge₁ ∨ τ = d.newEdge₂)) ∨
    (σ = d.left ∧ τ = d.newEdge₁) ∨
    (σ = d.right ∧ τ = d.newEdge₂) ∨
    (σ ∈ d.newCells ∧ τ ≠ d.edge ∧ S.sub d.edge τ)
end SubdivData
open scoped Classical in
public noncomputable def subdivideEdge (S : CellStructure γ) (d : S.SubdivData) : CellStructure γ where
  skel := d.skeleton
  faces := S.faces
  outerGraph := d.outer
  outerGraph_le := d.outer_le_skeleton
  boundary := d.newBoundary
  sub := d.subRel
  finite_vertexSet := by
    rw [d.skeleton_vertexSet]; exact S.finite_vertexSet.insert _
  finite_edgeSet := by
    rw [d.skeleton_edgeSet]
    exact ((S.finite_edgeSet.sdiff).insert _).insert _
  finite_faces := S.finite_faces
  disjoint_vertexSet_edgeSet := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [d.skeleton_vertexSet, Set.mem_insert_iff] at hz
    rw [d.skeleton_edgeSet, Set.mem_insert_iff, Set.mem_insert_iff] at hz'
    rcases hz with rfl | hz
    · rcases hz' with h | h | hz'
      · exact d.newVertex_ne₁ h
      · exact d.newVertex_ne₂ h
      · exact d.newVertex_notMem (S.mem_cells_of_mem_edgeSet hz'.1)
    · rcases hz' with rfl | rfl | hz'
      · exact d.newEdge₁_notMem (S.mem_cells_of_mem_vertexSet hz)
      · exact d.newEdge₂_notMem (S.mem_cells_of_mem_vertexSet hz)
      · exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet hz hz'.1
  disjoint_faces_vertexSet := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [d.skeleton_vertexSet, Set.mem_insert_iff] at hz'
    rcases hz' with rfl | hz'
    · exact d.newVertex_notMem (S.mem_cells_of_mem_faces hz)
    · exact Set.disjoint_left.1 S.disjoint_faces_vertexSet hz hz'
  disjoint_faces_edgeSet := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [d.skeleton_edgeSet, Set.mem_insert_iff, Set.mem_insert_iff] at hz'
    rcases hz' with rfl | rfl | hz'
    · exact d.newEdge₁_notMem (S.mem_cells_of_mem_faces hz)
    · exact d.newEdge₂_notMem (S.mem_cells_of_mem_faces hz)
    · exact Set.disjoint_left.1 S.disjoint_faces_edgeSet hz hz'.1
variable {S : CellStructure γ} (d : S.SubdivData)
@[simp] theorem subdivideEdge_skel : (S.subdivideEdge d).skel = d.skeleton := rfl
@[simp] theorem subdivideEdge_faces : (S.subdivideEdge d).faces = S.faces := rfl
@[simp] theorem subdivideEdge_outerGraph : (S.subdivideEdge d).outerGraph = d.outer := rfl
@[simp] theorem subdivideEdge_sub {σ τ : γ} :
    (S.subdivideEdge d).sub σ τ ↔ d.subRel σ τ := Iff.rfl
theorem subdivideEdge_cells : (S.subdivideEdge d).cells = (S.cells \ {d.edge}) ∪ d.newCells := by
  ext z
  simp only [cells, subdivideEdge_skel, subdivideEdge_faces, d.skeleton_vertexSet,
    d.skeleton_edgeSet, SubdivData.newCells, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_sdiff]
  constructor
  · rintro ((hz | hz) | hz)
    · rcases hz with rfl | hz
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨S.mem_cells_of_mem_vertexSet hz,
          S.vertexSet_ne_edgeSet hz d.edge_mem_edgeSet⟩
    · rcases hz with rfl | rfl | ⟨hz, hz'⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl ⟨S.mem_cells_of_mem_edgeSet hz, hz'⟩
    · exact Or.inl ⟨S.mem_cells_of_mem_faces hz, S.faces_ne_edgeSet hz d.edge_mem_edgeSet⟩
  · rintro (⟨hz, hz'⟩ | rfl | rfl | rfl)
    · rcases hz with (hz | hz) | hz
      · exact Or.inl (Or.inl (Or.inr hz))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hz, hz'⟩)))
      · exact Or.inr hz
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
public structure SplitData (S : CellStructure γ) where
  face : γ
  face₁ : γ
  face₂ : γ
  ear : Graph γ γ
  source : γ
  target : γ
  earWalk : List γ
  path₁ : List γ
  path₂ : List γ
  isPathGraph : ear.IsPathGraph source earWalk target
  isPath₁ : S.skel.IsPath source path₁ target
  isPath₂ : S.skel.IsPath source path₂ target
  ear_disjoint : Disjoint V(ear) E(ear)
  source_ne_target : source ≠ target
  face_mem : face ∈ S.faces
  vertexSet_inter : V(ear) ∩ V(S.skel) = {source, target}
  edge_fresh : ∀ ⦃f⦄, f ∈ E(ear) → f ∉ S.cells
  vertex_fresh : ∀ ⦃z⦄, z ∈ V(ear) → z ≠ source → z ≠ target → z ∉ S.cells
  face₁_notMem : face₁ ∉ S.cells
  face₂_notMem : face₂ ∉ S.cells
  face₁_notMem_ear : face₁ ∉ V(ear) ∪ E(ear)
  face₂_notMem_ear : face₂ ∉ V(ear) ∪ E(ear)
  face_ne : face₁ ≠ face₂
  sub_face : ∀ ⦃σ⦄, S.sub σ face ↔
    σ = face ∨ σ ∈ S.pathCells source path₁ ∪ S.pathCells source path₂
  paths_meet : S.pathCells source path₁ ∩ S.pathCells source path₂ = {source, target}
namespace SplitData
variable {S : CellStructure γ} (d : S.SplitData)
theorem paths_disjoint ⦃f : γ⦄ (h₁ : f ∈ d.path₁) (h₂ : f ∈ d.path₂) : False := by
  have hmem : f ∈ S.pathCells d.source d.path₁ ∩ S.pathCells d.source d.path₂ :=
    ⟨Or.inl h₁, Or.inl h₂⟩
  rw [d.paths_meet] at hmem
  have hfE : f ∈ E(S.skel) := d.isPath₁.isWalk.edge_mem h₁
  rcases hmem with rfl | rfl
  exacts [S.disjoint_vertexSet_edgeSet.ne_of_mem d.isPath₁.left_mem hfE rfl,
    S.disjoint_vertexSet_edgeSet.ne_of_mem d.isPath₁.right_mem hfE rfl]
public def earCells : Set γ := V(d.ear) ∪ E(d.ear)
public def newCells : Set γ := (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear) ∪ {d.face₁, d.face₂}
public def cells₁ : Set γ := S.pathCells d.source d.path₁
public def cells₂ : Set γ := S.pathCells d.source d.path₂
theorem source_mem_skel : d.source ∈ V(S.skel) := d.isPath₁.left_mem
theorem target_mem_skel : d.target ∈ V(S.skel) := d.isPath₁.right_mem
theorem source_mem_cells : d.source ∈ S.cells := S.mem_cells_of_mem_vertexSet d.source_mem_skel
theorem target_mem_cells : d.target ∈ S.cells := S.mem_cells_of_mem_vertexSet d.target_mem_skel
theorem face_mem_cells : d.face ∈ S.cells := S.mem_cells_of_mem_faces d.face_mem
theorem cells₁_subset : d.cells₁ ⊆ S.cells := pathCells_subset_cells d.isPath₁.isWalk
theorem cells₂_subset : d.cells₂ ⊆ S.cells := pathCells_subset_cells d.isPath₂.isWalk
theorem mem_cells_of_mem_ear_vertexSet {z : γ} (hz : z ∈ V(d.ear)) (h : z ∈ S.cells) :
    z = d.source ∨ z = d.target := by
  by_contra hcon
  push Not at hcon
  exact d.vertex_fresh hz hcon.1 hcon.2 h
variable {d}
theorem notMem_cells_of_mem_newCells {z : γ} (h : z ∈ d.newCells) : z ∉ S.cells := by
  rcases h with (⟨hz, hz'⟩ | hz) | hz
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    push Not at hz'
    exact d.vertex_fresh hz hz'.1 hz'.2
  · exact d.edge_fresh hz
  · rcases hz with rfl | rfl
    exacts [d.face₁_notMem, d.face₂_notMem]
theorem notMem_newCells_of_mem_cells {z : γ} (h : z ∈ S.cells) : z ∉ d.newCells := fun hz =>
  notMem_cells_of_mem_newCells hz h
variable (d)
theorem face_notMem_newCells : d.face ∉ d.newCells := notMem_newCells_of_mem_cells d.face_mem_cells
theorem face₁_mem_newCells : d.face₁ ∈ d.newCells := Or.inr (Or.inl rfl)
theorem face₂_mem_newCells : d.face₂ ∈ d.newCells := Or.inr (Or.inr rfl)
theorem disjoint_edgeSet : Disjoint E(S.skel) E(d.ear) :=
  Set.disjoint_left.2 fun _ hz hz' => d.edge_fresh hz' (S.mem_cells_of_mem_edgeSet hz)
theorem compatible : S.skel.Compatible d.ear :=
  Graph.Compatible.of_disjoint_edgeSet d.disjoint_edgeSet
public def skeleton : Graph γ γ := S.skel.union d.ear
@[simp] theorem skeleton_vertexSet : V(d.skeleton) = V(S.skel) ∪ V(d.ear) := rfl
@[simp] theorem skeleton_edgeSet : E(d.skeleton) = E(S.skel) ∪ E(d.ear) := rfl
theorem le_skeleton : S.skel ≤ d.skeleton := Graph.left_le_union _ _
theorem ear_le_skeleton : d.ear ≤ d.skeleton := d.compatible.right_le_union
theorem finite_ear_vertexSet : V(d.ear).Finite := by
  rw [d.isPathGraph.vertexSet_eq]; exact d.isPathGraph.isWalk.finite_walkVertices
theorem finite_ear_edgeSet : E(d.ear).Finite := by
  rw [d.isPathGraph.edgeSet_eq]; exact d.earWalk.finite_toSet
public def subRel : γ → γ → Prop := fun σ τ =>
  (σ ∉ d.newCells ∧ τ ∉ d.newCells ∧ σ ≠ d.face ∧ τ ≠ d.face ∧ S.sub σ τ) ∨
    (σ = τ ∧ σ ∈ d.newCells) ∨
    d.ear.Inc τ σ ∨
    (τ = d.face₁ ∧ (σ = d.face₁ ∨ σ ∈ d.earCells ∨ σ ∈ d.cells₁)) ∨
    (τ = d.face₂ ∧ (σ = d.face₂ ∨ σ ∈ d.earCells ∨ σ ∈ d.cells₂))
end SplitData
open scoped Classical in
public noncomputable def splitFace (S : CellStructure γ) (d : S.SplitData) : CellStructure γ where
  skel := d.skeleton
  faces := insert d.face₁ (insert d.face₂ (S.faces \ {d.face}))
  outerGraph := S.outerGraph
  outerGraph_le := S.outerGraph_le.trans d.le_skeleton
  boundary F :=
    if F = d.face₁ then d.path₁ ++ d.earWalk.reverse
    else if F = d.face₂ then d.path₂ ++ d.earWalk.reverse
    else S.boundary F
  sub := d.subRel
  finite_vertexSet := S.finite_vertexSet.union d.finite_ear_vertexSet
  finite_edgeSet := S.finite_edgeSet.union d.finite_ear_edgeSet
  finite_faces := ((S.finite_faces.sdiff).insert _).insert _
  disjoint_vertexSet_edgeSet := by
    rw [Set.disjoint_left]
    rintro z (hz | hz) (hz' | hz')
    · exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet hz hz'
    · exact d.edge_fresh hz' (S.mem_cells_of_mem_vertexSet hz)
    · rcases d.mem_cells_of_mem_ear_vertexSet hz (S.mem_cells_of_mem_edgeSet hz') with rfl | rfl
      · exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet d.source_mem_skel hz'
      · exact Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet d.target_mem_skel hz'
    · exact Set.disjoint_left.1 d.ear_disjoint hz hz'
  disjoint_faces_vertexSet := by
    rw [Set.disjoint_left]
    rintro z hz (hz' | hz')
    · rcases hz with rfl | rfl | ⟨hz, -⟩
      · exact d.face₁_notMem (S.mem_cells_of_mem_vertexSet hz')
      · exact d.face₂_notMem (S.mem_cells_of_mem_vertexSet hz')
      · exact Set.disjoint_left.1 S.disjoint_faces_vertexSet hz hz'
    · rcases hz with rfl | rfl | ⟨hz, -⟩
      · exact d.face₁_notMem_ear (Or.inl hz')
      · exact d.face₂_notMem_ear (Or.inl hz')
      · rcases d.mem_cells_of_mem_ear_vertexSet hz' (S.mem_cells_of_mem_faces hz) with rfl | rfl
        · exact Set.disjoint_left.1 S.disjoint_faces_vertexSet hz d.source_mem_skel
        · exact Set.disjoint_left.1 S.disjoint_faces_vertexSet hz d.target_mem_skel
  disjoint_faces_edgeSet := by
    rw [Set.disjoint_left]
    rintro z hz (hz' | hz')
    · rcases hz with rfl | rfl | ⟨hz, -⟩
      · exact d.face₁_notMem (S.mem_cells_of_mem_edgeSet hz')
      · exact d.face₂_notMem (S.mem_cells_of_mem_edgeSet hz')
      · exact Set.disjoint_left.1 S.disjoint_faces_edgeSet hz hz'
    · rcases hz with rfl | rfl | ⟨hz, -⟩
      · exact d.face₁_notMem_ear (Or.inr hz')
      · exact d.face₂_notMem_ear (Or.inr hz')
      · exact d.edge_fresh hz' (S.mem_cells_of_mem_faces hz)
variable {S : CellStructure γ} (c : S.SplitData)
@[simp] theorem splitFace_skel : (S.splitFace c).skel = c.skeleton := rfl
@[simp] theorem splitFace_faces :
    (S.splitFace c).faces = insert c.face₁ (insert c.face₂ (S.faces \ {c.face})) := rfl
@[simp] theorem splitFace_outerGraph : (S.splitFace c).outerGraph = S.outerGraph := rfl
@[simp] theorem splitFace_sub {σ τ : γ} : (S.splitFace c).sub σ τ ↔ c.subRel σ τ := Iff.rfl
theorem splitFace_cells : (S.splitFace c).cells = (S.cells \ {c.face}) ∪ c.newCells := by
  ext z
  simp only [cells, splitFace_skel, splitFace_faces, c.skeleton_vertexSet, c.skeleton_edgeSet,
    SplitData.newCells, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
  constructor
  · rintro ((hz | hz) | hz)
    · rcases hz with hz | hz
      · exact Or.inl ⟨S.mem_cells_of_mem_vertexSet hz,
          fun h => S.faces_ne_vertexSet c.face_mem hz h.symm⟩
      · by_cases hcell : z ∈ S.cells
        · rcases c.mem_cells_of_mem_ear_vertexSet hz hcell with rfl | rfl
          · exact Or.inl ⟨c.source_mem_cells,
              fun h => S.faces_ne_vertexSet c.face_mem c.source_mem_skel h.symm⟩
          · exact Or.inl ⟨c.target_mem_cells,
              fun h => S.faces_ne_vertexSet c.face_mem c.target_mem_skel h.symm⟩
        · refine Or.inr (Or.inl (Or.inl ⟨hz, ?_⟩))
          rintro (rfl | rfl)
          exacts [hcell c.source_mem_cells, hcell c.target_mem_cells]
    · rcases hz with hz | hz
      · exact Or.inl ⟨S.mem_cells_of_mem_edgeSet hz,
          fun h => S.faces_ne_edgeSet c.face_mem hz h.symm⟩
      · exact Or.inr (Or.inl (Or.inr hz))
    · rcases hz with rfl | rfl | ⟨hz, hz'⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl ⟨S.mem_cells_of_mem_faces hz, hz'⟩
  · rintro (⟨hz, hz'⟩ | ((⟨hz, -⟩ | hz) | (rfl | rfl)))
    · rcases hz with (hz | hz) | hz
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inl (Or.inr (Or.inl hz))
      · exact Or.inr (Or.inr (Or.inr ⟨hz, hz'⟩))
    · exact Or.inl (Or.inl (Or.inr hz))
    · exact Or.inl (Or.inr (Or.inr hz))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
end CellStructure
public inductive GeneratedStructure (S₀ : CellStructure γ) : CellStructure γ → Prop
  | base : GeneratedStructure S₀ S₀
  | subdivideEdge {S : CellStructure γ} (h : GeneratedStructure S₀ S) (d : S.SubdivData) :
      GeneratedStructure S₀ (S.subdivideEdge d)
  | splitFace {S : CellStructure γ} (h : GeneratedStructure S₀ S) (d : S.SplitData) :
      GeneratedStructure S₀ (S.splitFace d)
namespace CellStructure
public structure CombInvariants (S : CellStructure γ) : Prop where
  sub_mem_left : ∀ ⦃σ τ⦄, S.sub σ τ → σ ∈ S.cells
  sub_mem_right : ∀ ⦃σ τ⦄, S.sub σ τ → τ ∈ S.cells
  sub_refl : ∀ ⦃σ⦄, σ ∈ S.cells → S.sub σ σ
  sub_isLink : ∀ ⦃f a b⦄, S.skel.IsLink f a b → S.sub a f
  face_maximal : ∀ ⦃F τ⦄, F ∈ S.faces → S.sub F τ → τ = F
  nonboundary_edge : ∀ ⦃F⦄, F ∈ S.faces → ∃ f ∈ E(S.skel), f ∉ E(S.outerGraph) ∧ S.sub f F
  mem_face : ∀ ⦃σ⦄, σ ∈ S.cells → ∃ F ∈ S.faces, S.sub σ F
  outerEdge_unique : OuterEdgeUniqueFace S
namespace CombInvariants
theorem sub_isLink' {S : CellStructure γ} (hS : S.CombInvariants) ⦃f a b : γ⦄
    (h : S.skel.IsLink f a b) : S.sub b f := hS.sub_isLink h.symm
end CombInvariants
namespace SubdivData
variable {S : CellStructure γ} (d : S.SubdivData)
theorem subRel_of_old {σ τ : γ} (hσc : σ ∈ S.cells) (hτc : τ ∈ S.cells)
    (hσ : σ ≠ d.edge) (hτ : τ ≠ d.edge) (h : S.sub σ τ) : d.subRel σ τ :=
  Or.inl ⟨notMem_newCells_of_mem_cells hσc, notMem_newCells_of_mem_cells hτc, hσ, hτ, h⟩
theorem old_subRel_iff {σ τ : γ} (hσc : σ ∈ S.cells) (hτc : τ ∈ S.cells)
    (hσ : σ ≠ d.edge) (hτ : τ ≠ d.edge) : d.subRel σ τ ↔ S.sub σ τ := by
  refine ⟨fun h => ?_, d.subRel_of_old hσc hτc hσ hτ⟩
  rcases h with ⟨-, -, -, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -, -⟩
  · exact h
  · exact absurd hσc (notMem_cells_of_mem_newCells h)
  · exact absurd (h ▸ hσc) d.newVertex_notMem
  · exact absurd (h ▸ hτc) d.newEdge₁_notMem
  · exact absurd (h ▸ hτc) d.newEdge₂_notMem
  · exact absurd hσc (notMem_cells_of_mem_newCells h)
theorem newCells_subRel_iff {σ τ : γ} (hσ : σ ∈ d.newCells) (hτc : τ ∈ S.cells) :
    d.subRel σ τ ↔ (τ ≠ d.edge ∧ S.sub d.edge τ) := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hσ, h.1, h.2⟩))))⟩
  rcases h with ⟨h, -, -, -, -⟩ | ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
  · exact absurd hσ h
  · exact absurd (h ▸ hσ) (notMem_newCells_of_mem_cells hτc)
  · exact absurd (h ▸ hτc) d.newEdge₁_notMem
  · exact absurd (h ▸ hτc) d.newEdge₂_notMem
  · exact absurd (h ▸ hτc) d.newEdge₁_notMem
  · exact absurd (h ▸ hτc) d.newEdge₂_notMem
  · exact h.2
theorem mem_subdivideEdge_cells_of_old {z : γ} (hz : z ∈ S.cells) (hze : z ≠ d.edge) :
    z ∈ (S.subdivideEdge d).cells := by
  rw [subdivideEdge_cells]; exact Or.inl ⟨hz, hze⟩
theorem mem_subdivideEdge_cells_of_new {z : γ} (hz : z ∈ d.newCells) :
    z ∈ (S.subdivideEdge d).cells := by
  rw [subdivideEdge_cells]; exact Or.inr hz
theorem left_ne_edge : d.left ≠ d.edge :=
  S.vertexSet_ne_edgeSet d.isLink.left_mem d.edge_mem_edgeSet
theorem right_ne_edge : d.right ≠ d.edge :=
  S.vertexSet_ne_edgeSet d.isLink.right_mem d.edge_mem_edgeSet
theorem combInvariants (hS : S.CombInvariants) : (S.subdivideEdge d).CombInvariants where
  sub_mem_left := by
    rintro σ τ (⟨-, -, hσ, -, h⟩ | ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h, -, -⟩)
    · exact d.mem_subdivideEdge_cells_of_old (hS.sub_mem_left h) hσ
    · exact d.mem_subdivideEdge_cells_of_new h
    · exact d.mem_subdivideEdge_cells_of_new (Or.inl rfl)
    · exact d.mem_subdivideEdge_cells_of_old d.left_mem_cells d.left_ne_edge
    · exact d.mem_subdivideEdge_cells_of_old d.right_mem_cells d.right_ne_edge
    · exact d.mem_subdivideEdge_cells_of_new h
  sub_mem_right := by
    rintro σ τ (⟨-, -, -, hτ, h⟩ | ⟨rfl, h⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hτ, h⟩)
    · exact d.mem_subdivideEdge_cells_of_old (hS.sub_mem_right h) hτ
    · exact d.mem_subdivideEdge_cells_of_new h
    · exact d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl))
    · exact d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl))
    · exact d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl))
    · exact d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl))
    · exact d.mem_subdivideEdge_cells_of_old (hS.sub_mem_right h) hτ
  sub_refl := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσ, hσe⟩ | hσ
    · exact d.subRel_of_old hσ hσ hσe hσe (hS.sub_refl hσ)
    · exact Or.inr (Or.inl ⟨rfl, hσ⟩)
  sub_isLink := by
    intro f a b hl
    rw [subdivideEdge_skel, d.skeleton_isLink] at hl
    rcases hl with ⟨hl, hfe, -, -⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · exact d.subRel_of_old (S.mem_cells_of_mem_vertexSet hl.left_mem)
        (S.mem_cells_of_mem_edgeSet hl.edge_mem)
        (S.vertexSet_ne_edgeSet hl.left_mem d.edge_mem_edgeSet) hfe (hS.sub_isLink hl)
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  face_maximal := by
    intro F τ hF h
    rw [subdivideEdge_faces] at hF
    have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
    have hFe : F ≠ d.edge := S.faces_ne_edgeSet hF d.edge_mem_edgeSet
    rcases h with ⟨-, -, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -, -⟩
    · exact hS.face_maximal hF h
    · exact h.symm
    · exact absurd (h ▸ hFc) d.newVertex_notMem
    · exact absurd (S.faces_ne_vertexSet hF d.isLink.left_mem) (not_not.2 h)
    · exact absurd (S.faces_ne_vertexSet hF d.isLink.right_mem) (not_not.2 h)
    · exact absurd hFc (notMem_cells_of_mem_newCells h)
  nonboundary_edge := by
    intro F hF
    rw [subdivideEdge_faces] at hF
    obtain ⟨f, hfE, hfO, hfsub⟩ := hS.nonboundary_edge hF
    have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
    have hFe : F ≠ d.edge := S.faces_ne_edgeSet hF d.edge_mem_edgeSet
    by_cases hfe : f = d.edge
    · subst hfe
      refine ⟨d.newEdge₁, ?_, ?_, ?_⟩
      · rw [subdivideEdge_skel, d.skeleton_edgeSet]; exact Set.mem_insert _ _
      · rw [subdivideEdge_outerGraph, d.outer_eq hfO]; exact d.newEdge₁_notMem_outer
      · exact (d.newCells_subRel_iff (Or.inr (Or.inl rfl)) hFc).2 ⟨hFe, hfsub⟩
    · refine ⟨f, ?_, ?_, ?_⟩
      · rw [subdivideEdge_skel, d.skeleton_edgeSet]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hfE, hfe⟩)
      · rw [subdivideEdge_outerGraph]
        rintro (⟨hz, -⟩ | ⟨hz, -⟩)
        · exact hfO hz
        · rcases hz with rfl | rfl
          exacts [d.newEdge₁_notMem (S.mem_cells_of_mem_edgeSet hfE),
            d.newEdge₂_notMem (S.mem_cells_of_mem_edgeSet hfE)]
      · exact d.subRel_of_old (S.mem_cells_of_mem_edgeSet hfE) hFc hfe hFe hfsub
  mem_face := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσ, hσe⟩ | hσ
    · obtain ⟨F, hF, hsub⟩ := hS.mem_face hσ
      exact ⟨F, hF, d.subRel_of_old hσ (S.mem_cells_of_mem_faces hF) hσe
        (S.faces_ne_edgeSet hF d.edge_mem_edgeSet) hsub⟩
    · obtain ⟨F, hF, hsub⟩ := hS.mem_face d.edge_mem_cells
      exact ⟨F, hF, (d.newCells_subRel_iff hσ (S.mem_cells_of_mem_faces hF)).2
        ⟨S.faces_ne_edgeSet hF d.edge_mem_edgeSet, hsub⟩⟩
  outerEdge_unique := by
    intro f hf
    rw [subdivideEdge_outerGraph, outer, subdivGraph_edgeSet] at hf
    rcases hf with ⟨hfO, hfe⟩ | ⟨hfnew, hlink⟩
    · obtain ⟨F, ⟨hF, hsub⟩, huniq⟩ := hS.outerEdge_unique hfO
      have hfc : f ∈ S.cells :=
        S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hfO)
      refine ⟨F, ⟨hF, d.subRel_of_old hfc (S.mem_cells_of_mem_faces hF) hfe
        (S.faces_ne_edgeSet hF d.edge_mem_edgeSet) hsub⟩, fun T hT => ?_⟩
      exact huniq T ⟨hT.1, (d.old_subRel_iff hfc (S.mem_cells_of_mem_faces hT.1) hfe
        (S.faces_ne_edgeSet hT.1 d.edge_mem_edgeSet)).1 hT.2⟩
    · have hfnew' : f ∈ d.newCells := by
        rcases hfnew with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      obtain ⟨F, ⟨hF, hsub⟩, huniq⟩ := hS.outerEdge_unique hlink.edge_mem
      refine ⟨F, ⟨hF, (d.newCells_subRel_iff hfnew' (S.mem_cells_of_mem_faces hF)).2
        ⟨S.faces_ne_edgeSet hF d.edge_mem_edgeSet, hsub⟩⟩, fun T hT => ?_⟩
      exact huniq T ⟨hT.1, ((d.newCells_subRel_iff hfnew'
        (S.mem_cells_of_mem_faces hT.1)).1 hT.2).2⟩
open scoped Classical in
public noncomputable def parent : γ → γ := fun σ => if σ ∈ d.newCells then d.edge else σ
theorem parent_of_mem_newCells {σ : γ} (h : σ ∈ d.newCells) : d.parent σ = d.edge := by
  rw [parent]; exact if_pos h
theorem parent_of_notMem_newCells {σ : γ} (h : σ ∉ d.newCells) : d.parent σ = σ := by
  rw [parent]; exact if_neg h
theorem parent_of_mem_cells {σ : γ} (h : σ ∈ S.cells) : d.parent σ = σ :=
  d.parent_of_notMem_newCells (notMem_newCells_of_mem_cells h)
theorem sub_parent (hS : S.CombInvariants) {σ τ : γ} (h : (S.subdivideEdge d).sub σ τ) :
    S.sub (d.parent σ) (d.parent τ) := by
  rcases h with ⟨hσ, hτ, -, -, h⟩ | ⟨rfl, hσ⟩ | ⟨rfl, hτ⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hσ, -, h⟩
  · rw [d.parent_of_notMem_newCells hσ, d.parent_of_notMem_newCells hτ]; exact h
  · rw [d.parent_of_mem_newCells hσ]; exact hS.sub_refl d.edge_mem_cells
  · rw [d.parent_of_mem_newCells (Or.inl rfl)]
    rcases hτ with rfl | rfl
    · rw [d.parent_of_mem_newCells (Or.inr (Or.inl rfl))]; exact hS.sub_refl d.edge_mem_cells
    · rw [d.parent_of_mem_newCells (Or.inr (Or.inr rfl))]; exact hS.sub_refl d.edge_mem_cells
  · rw [d.parent_of_mem_cells d.left_mem_cells, d.parent_of_mem_newCells (Or.inr (Or.inl rfl))]
    exact hS.sub_isLink d.isLink
  · rw [d.parent_of_mem_cells d.right_mem_cells, d.parent_of_mem_newCells (Or.inr (Or.inr rfl))]
    exact hS.sub_isLink' d.isLink
  · rw [d.parent_of_mem_newCells hσ, d.parent_of_mem_cells (hS.sub_mem_right h)]; exact h
end SubdivData
namespace SplitData
variable {S : CellStructure γ} (d : S.SplitData)
theorem source_mem_cells₁ : d.source ∈ d.cells₁ := Or.inr Graph.mem_walkVertices_self
theorem target_mem_cells₁ : d.target ∈ d.cells₁ := Or.inr d.isPath₁.target_mem_walkVertices
theorem cells₁_ne_face {σ : γ} (h : σ ∈ d.cells₁) : σ ≠ d.face := by
  rcases h with h | h
  · exact fun heq => S.faces_ne_edgeSet d.face_mem (d.isPath₁.edge_mem h) heq.symm
  · exact fun heq =>
      S.faces_ne_vertexSet d.face_mem (d.isPath₁.isWalk.walkVertices_subset h) heq.symm
theorem cells₂_ne_face {σ : γ} (h : σ ∈ d.cells₂) : σ ≠ d.face := by
  rcases h with h | h
  · exact fun heq => S.faces_ne_edgeSet d.face_mem (d.isPath₂.edge_mem h) heq.symm
  · exact fun heq =>
      S.faces_ne_vertexSet d.face_mem (d.isPath₂.isWalk.walkVertices_subset h) heq.symm
theorem notMem_faces_of_mem_cells₁ {σ : γ} (h : σ ∈ d.cells₁) (hσ : σ ∈ S.faces) : False := by
  rcases h with h | h
  · exact S.faces_ne_edgeSet hσ (d.isPath₁.edge_mem h) rfl
  · exact S.faces_ne_vertexSet hσ (d.isPath₁.isWalk.walkVertices_subset h) rfl
theorem notMem_faces_of_mem_cells₂ {σ : γ} (h : σ ∈ d.cells₂) (hσ : σ ∈ S.faces) : False := by
  rcases h with h | h
  · exact S.faces_ne_edgeSet hσ (d.isPath₂.edge_mem h) rfl
  · exact S.faces_ne_vertexSet hσ (d.isPath₂.isWalk.walkVertices_subset h) rfl
theorem edge_mem_cells₁_iff {f : γ} (hf : f ∈ E(S.skel)) : f ∈ d.cells₁ ↔ f ∈ d.path₁ := by
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | h
  · exact h
  · exact absurd rfl (S.vertexSet_ne_edgeSet (d.isPath₁.isWalk.walkVertices_subset h) hf)
theorem edge_mem_cells₂_iff {f : γ} (hf : f ∈ E(S.skel)) : f ∈ d.cells₂ ↔ f ∈ d.path₂ := by
  refine ⟨fun h => ?_, fun h => Or.inl h⟩
  rcases h with h | h
  · exact h
  · exact absurd rfl (S.vertexSet_ne_edgeSet (d.isPath₂.isWalk.walkVertices_subset h) hf)
theorem exists_ear_edge : ∃ f, f ∈ E(d.ear) := by
  rcases hw : d.earWalk with _ | ⟨f, rest⟩
  · exfalso
    have hmem := d.isPathGraph.target_mem
    rw [d.isPathGraph.vertexSet_eq, hw, Graph.walkVertices_nil, Set.mem_singleton_iff] at hmem
    exact d.source_ne_target hmem.symm
  · exact ⟨f, d.isPathGraph.mem_edgeSet (by rw [hw]; exact List.mem_cons_self ..)⟩
theorem subRel_of_old {σ τ : γ} (hσc : σ ∈ S.cells) (hτc : τ ∈ S.cells)
    (hσ : σ ≠ d.face) (hτ : τ ≠ d.face) (h : S.sub σ τ) : d.subRel σ τ :=
  Or.inl ⟨notMem_newCells_of_mem_cells hσc, notMem_newCells_of_mem_cells hτc, hσ, hτ, h⟩
theorem old_subRel_iff {σ τ : γ} (hσc : σ ∈ S.cells) (hτc : τ ∈ S.cells)
    (hσ : σ ≠ d.face) (hτ : τ ≠ d.face) : d.subRel σ τ ↔ S.sub σ τ := by
  refine ⟨fun h => ?_, d.subRel_of_old hσc hτc hσ hτ⟩
  rcases h with ⟨-, -, -, -, h⟩ | ⟨-, h⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd hσc (notMem_cells_of_mem_newCells h)
  · exact absurd hτc (d.edge_fresh h.edge_mem)
  · exact absurd (h ▸ hτc) d.face₁_notMem
  · exact absurd (h ▸ hτc) d.face₂_notMem
theorem subRel_face₁_iff {σ : γ} :
    d.subRel σ d.face₁ ↔ (σ = d.face₁ ∨ σ ∈ d.earCells ∨ σ ∈ d.cells₁) := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩
  rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd d.face₁_mem_newCells h
  · exact Or.inl h
  · exact absurd h.edge_mem fun hh => d.face₁_notMem_ear (Or.inr hh)
  · exact h
  · exact absurd h d.face_ne
theorem subRel_face₂_iff {σ : γ} :
    d.subRel σ d.face₂ ↔ (σ = d.face₂ ∨ σ ∈ d.earCells ∨ σ ∈ d.cells₂) := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))⟩
  rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd d.face₂_mem_newCells h
  · exact Or.inl h
  · exact absurd h.edge_mem fun hh => d.face₂_notMem_ear (Or.inr hh)
  · exact absurd h.symm d.face_ne
  · exact h
theorem mem_splitFace_cells_of_old {z : γ} (hz : z ∈ S.cells) (hzf : z ≠ d.face) :
    z ∈ (S.splitFace d).cells := by
  rw [splitFace_cells]; exact Or.inl ⟨hz, hzf⟩
theorem mem_splitFace_cells_of_new {z : γ} (hz : z ∈ d.newCells) :
    z ∈ (S.splitFace d).cells := by
  rw [splitFace_cells]; exact Or.inr hz
theorem mem_splitFace_cells_of_ear {z : γ} (hz : z ∈ d.earCells) :
    z ∈ (S.splitFace d).cells := by
  rcases hz with hz | hz
  · by_cases hc : z ∈ S.cells
    · rcases d.mem_cells_of_mem_ear_vertexSet hz hc with rfl | rfl
      · exact d.mem_splitFace_cells_of_old hc fun h =>
          S.faces_ne_vertexSet d.face_mem d.source_mem_skel h.symm
      · exact d.mem_splitFace_cells_of_old hc fun h =>
          S.faces_ne_vertexSet d.face_mem d.target_mem_skel h.symm
    · refine d.mem_splitFace_cells_of_new (Or.inl (Or.inl ⟨hz, ?_⟩))
      rintro (rfl | rfl)
      exacts [hc d.source_mem_cells, hc d.target_mem_cells]
  · exact d.mem_splitFace_cells_of_new (Or.inl (Or.inr hz))
theorem combInvariants (hS : S.CombInvariants) : (S.splitFace d).CombInvariants where
  sub_mem_left := by
    rintro σ τ (⟨-, -, hσ, -, h⟩ | ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h⟩)
    · exact d.mem_splitFace_cells_of_old (hS.sub_mem_left h) hσ
    · exact d.mem_splitFace_cells_of_new h
    · exact d.mem_splitFace_cells_of_ear (Or.inl h.vertex_mem)
    · rcases h with rfl | h | h
      · exact d.mem_splitFace_cells_of_new d.face₁_mem_newCells
      · exact d.mem_splitFace_cells_of_ear h
      · exact d.mem_splitFace_cells_of_old (d.cells₁_subset h) (d.cells₁_ne_face h)
    · rcases h with rfl | h | h
      · exact d.mem_splitFace_cells_of_new d.face₂_mem_newCells
      · exact d.mem_splitFace_cells_of_ear h
      · exact d.mem_splitFace_cells_of_old (d.cells₂_subset h) (d.cells₂_ne_face h)
  sub_mem_right := by
    rintro σ τ (⟨-, -, -, hτ, h⟩ | ⟨rfl, h⟩ | h | ⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact d.mem_splitFace_cells_of_old (hS.sub_mem_right h) hτ
    · exact d.mem_splitFace_cells_of_new h
    · exact d.mem_splitFace_cells_of_ear (Or.inr h.edge_mem)
    · exact d.mem_splitFace_cells_of_new d.face₁_mem_newCells
    · exact d.mem_splitFace_cells_of_new d.face₂_mem_newCells
  sub_refl := by
    intro σ hσ
    rw [splitFace_cells] at hσ
    rcases hσ with ⟨hσ, hσf⟩ | hσ
    · exact d.subRel_of_old hσ hσ hσf hσf (hS.sub_refl hσ)
    · exact Or.inr (Or.inl ⟨rfl, hσ⟩)
  sub_isLink := by
    intro f a b hl
    rw [splitFace_skel, skeleton, d.compatible.union_isLink] at hl
    rcases hl with hl | hl
    · exact d.subRel_of_old (S.mem_cells_of_mem_vertexSet hl.left_mem)
        (S.mem_cells_of_mem_edgeSet hl.edge_mem)
        (fun h => S.faces_ne_vertexSet d.face_mem hl.left_mem h.symm)
        (fun h => S.faces_ne_edgeSet d.face_mem hl.edge_mem h.symm) (hS.sub_isLink hl)
    · exact Or.inr (Or.inr (Or.inl ⟨b, hl⟩))
  face_maximal := by
    intro F τ hF h
    rw [splitFace_faces] at hF
    rcases hF with rfl | rfl | ⟨hF, hFne⟩
    · rcases h with ⟨h, -, -, -, -⟩ | ⟨h, -⟩ | h | ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd d.face₁_mem_newCells h
      · exact h.symm
      · exact absurd h.vertex_mem fun hh => d.face₁_notMem_ear (Or.inl hh)
      · exact h
      · rcases h with h | h | h
        · exact absurd h d.face_ne
        · exact absurd h d.face₁_notMem_ear
        · exact absurd (d.cells₂_subset h) d.face₁_notMem
    · rcases h with ⟨h, -, -, -, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd d.face₂_mem_newCells h
      · exact h.symm
      · exact absurd h.vertex_mem fun hh => d.face₂_notMem_ear (Or.inl hh)
      · rcases h with h | h | h
        · exact absurd h.symm d.face_ne
        · exact absurd h d.face₂_notMem_ear
        · exact absurd (d.cells₁_subset h) d.face₂_notMem
      · exact h
    · have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
      have hFear : F ∉ d.earCells := by
        rintro (hh | hh)
        · rcases d.mem_cells_of_mem_ear_vertexSet hh hFc with rfl | rfl
          exacts [S.faces_ne_vertexSet hF d.source_mem_skel rfl,
            S.faces_ne_vertexSet hF d.target_mem_skel rfl]
        · exact d.edge_fresh hh hFc
      rcases h with ⟨-, -, -, -, h⟩ | ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h⟩
      · exact hS.face_maximal hF h
      · exact absurd hFc (notMem_cells_of_mem_newCells h)
      · exact absurd (Or.inl h.vertex_mem) hFear
      · rcases h with rfl | h | h
        · exact absurd hFc d.face₁_notMem
        · exact absurd h hFear
        · exact (d.notMem_faces_of_mem_cells₁ h hF).elim
      · rcases h with rfl | h | h
        · exact absurd hFc d.face₂_notMem
        · exact absurd h hFear
        · exact (d.notMem_faces_of_mem_cells₂ h hF).elim
  nonboundary_edge := by
    intro F hF
    rw [splitFace_faces] at hF
    obtain ⟨f, hf⟩ := d.exists_ear_edge
    have hfnew : f ∈ E((S.splitFace d).skel) := Or.inr hf
    have hfout : f ∉ E((S.splitFace d).outerGraph) := by
      rw [splitFace_outerGraph]
      exact fun hh => d.edge_fresh hf (S.mem_cells_of_mem_edgeSet (S.outerGraph_le.edgeSet_mono hh))
    rcases hF with rfl | rfl | ⟨hF, hFne⟩
    · exact ⟨f, hfnew, hfout, d.subRel_face₁_iff.2 (Or.inr (Or.inl (Or.inr hf)))⟩
    · exact ⟨f, hfnew, hfout, d.subRel_face₂_iff.2 (Or.inr (Or.inl (Or.inr hf)))⟩
    · obtain ⟨g, hgE, hgO, hgsub⟩ := hS.nonboundary_edge hF
      refine ⟨g, Or.inl hgE, hgO, d.subRel_of_old (S.mem_cells_of_mem_edgeSet hgE)
        (S.mem_cells_of_mem_faces hF) (fun h => S.faces_ne_edgeSet d.face_mem hgE h.symm)
        hFne hgsub⟩
  mem_face := by
    intro σ hσ
    rw [splitFace_cells] at hσ
    rcases hσ with ⟨hσ, hσf⟩ | hσ
    · obtain ⟨F, hF, hsub⟩ := hS.mem_face hσ
      by_cases hFf : F = d.face
      · subst hFf
        rcases d.sub_face.1 hsub with h | h | h
        · exact absurd h hσf
        · exact ⟨d.face₁, Set.mem_insert _ _, d.subRel_face₁_iff.2 (Or.inr (Or.inr h))⟩
        · exact ⟨d.face₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
            d.subRel_face₂_iff.2 (Or.inr (Or.inr h))⟩
      · exact ⟨F, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hF, hFf⟩),
          d.subRel_of_old hσ (S.mem_cells_of_mem_faces hF) hσf
            hFf hsub⟩
    · rcases hσ with (⟨hσ, -⟩ | hσ) | hσ
      · exact ⟨d.face₁, Set.mem_insert _ _,
          d.subRel_face₁_iff.2 (Or.inr (Or.inl (Or.inl hσ)))⟩
      · exact ⟨d.face₁, Set.mem_insert _ _,
          d.subRel_face₁_iff.2 (Or.inr (Or.inl (Or.inr hσ)))⟩
      · rcases hσ with rfl | rfl
        · exact ⟨d.face₁, Set.mem_insert _ _, d.subRel_face₁_iff.2 (Or.inl rfl)⟩
        · exact ⟨d.face₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
            d.subRel_face₂_iff.2 (Or.inl rfl)⟩
  outerEdge_unique := by
    intro f hf
    rw [splitFace_outerGraph] at hf
    have hfE : f ∈ E(S.skel) := S.outerGraph_le.edgeSet_mono hf
    have hfc : f ∈ S.cells := S.mem_cells_of_mem_edgeSet hfE
    have hff : f ≠ d.face := fun h => S.faces_ne_edgeSet d.face_mem hfE h.symm
    have hfear : f ∉ d.earCells := by
      rintro (hh | hh)
      · rcases d.mem_cells_of_mem_ear_vertexSet hh hfc with rfl | rfl
        exacts [S.vertexSet_ne_edgeSet d.source_mem_skel hfE rfl,
          S.vertexSet_ne_edgeSet d.target_mem_skel hfE rfl]
      · exact d.edge_fresh hh hfc
    obtain ⟨F, ⟨hF, hsub⟩, huniq⟩ := hS.outerEdge_unique hf
    by_cases hFf : F = d.face
    · subst hFf
      have hcells : f ∈ d.cells₁ ∨ f ∈ d.cells₂ := by
        rcases d.sub_face.1 hsub with h | h | h
        exacts [absurd h hff, Or.inl h, Or.inr h]
      have hexcl : ¬ (f ∈ d.cells₁ ∧ f ∈ d.cells₂) := fun ⟨h₁, h₂⟩ =>
        d.paths_disjoint ((d.edge_mem_cells₁_iff hfE).1 h₁) ((d.edge_mem_cells₂_iff hfE).1 h₂)
      have hother : ∀ T, T ∈ S.faces → T ≠ d.face → ¬ S.sub f T := fun T hT hTf hsubT =>
        hTf (huniq T ⟨hT, hsubT⟩ ▸ rfl)
      rcases hcells with h | h
      · refine ⟨d.face₁, ⟨Set.mem_insert _ _, d.subRel_face₁_iff.2 (Or.inr (Or.inr h))⟩,
          fun T hT => ?_⟩
        rcases hT.1 with rfl | rfl | ⟨hT', hT''⟩
        · rfl
        · rcases d.subRel_face₂_iff.1 hT.2 with hh | hh | hh
          · exact absurd (hh ▸ hfc) d.face₂_notMem
          · exact absurd hh hfear
          · exact absurd ⟨h, hh⟩ hexcl
        · exact absurd ((d.old_subRel_iff hfc (S.mem_cells_of_mem_faces hT') hff hT'').1 hT.2)
            (hother T hT' hT'')
      · refine ⟨d.face₂, ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),
          d.subRel_face₂_iff.2 (Or.inr (Or.inr h))⟩, fun T hT => ?_⟩
        rcases hT.1 with rfl | rfl | ⟨hT', hT''⟩
        · rcases d.subRel_face₁_iff.1 hT.2 with hh | hh | hh
          · exact absurd (hh ▸ hfc) d.face₁_notMem
          · exact absurd hh hfear
          · exact absurd ⟨hh, h⟩ hexcl
        · rfl
        · exact absurd ((d.old_subRel_iff hfc (S.mem_cells_of_mem_faces hT') hff hT'').1 hT.2)
            (hother T hT' hT'')
    · refine ⟨F, ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hF, hFf⟩),
        d.subRel_of_old hfc (S.mem_cells_of_mem_faces hF) hff hFf hsub⟩, fun T hT => ?_⟩
      rcases hT.1 with rfl | rfl | ⟨hT', hT''⟩
      · rcases d.subRel_face₁_iff.1 hT.2 with hh | hh | hh
        · exact absurd (hh ▸ hfc) d.face₁_notMem
        · exact absurd hh hfear
        · exact absurd (huniq d.face ⟨d.face_mem, d.sub_face.2 (Or.inr (Or.inl hh))⟩).symm hFf
      · rcases d.subRel_face₂_iff.1 hT.2 with hh | hh | hh
        · exact absurd (hh ▸ hfc) d.face₂_notMem
        · exact absurd hh hfear
        · exact absurd (huniq d.face ⟨d.face_mem, d.sub_face.2 (Or.inr (Or.inr hh))⟩).symm hFf
      · exact huniq T ⟨hT', (d.old_subRel_iff hfc (S.mem_cells_of_mem_faces hT') hff hT'').1 hT.2⟩
open scoped Classical in
public noncomputable def parent : γ → γ := fun σ => if σ ∈ d.newCells then d.face else σ
theorem parent_of_mem_newCells {σ : γ} (h : σ ∈ d.newCells) : d.parent σ = d.face := by
  rw [parent]; exact if_pos h
theorem parent_of_notMem_newCells {σ : γ} (h : σ ∉ d.newCells) : d.parent σ = σ := by
  rw [parent]; exact if_neg h
theorem parent_of_mem_cells {σ : γ} (h : σ ∈ S.cells) : d.parent σ = σ :=
  d.parent_of_notMem_newCells (notMem_newCells_of_mem_cells h)
theorem sub_parent_of_mem_cells₁ {σ : γ} (h : σ ∈ d.cells₁) : S.sub (d.parent σ) d.face := by
  rw [d.parent_of_mem_cells (d.cells₁_subset h)]; exact d.sub_face.2 (Or.inr (Or.inl h))
theorem sub_parent_of_mem_cells₂ {σ : γ} (h : σ ∈ d.cells₂) : S.sub (d.parent σ) d.face := by
  rw [d.parent_of_mem_cells (d.cells₂_subset h)]; exact d.sub_face.2 (Or.inr (Or.inr h))
theorem sub_parent_of_mem_earCells (hS : S.CombInvariants) {σ : γ} (h : σ ∈ d.earCells) :
    S.sub (d.parent σ) d.face := by
  rcases h with h | h
  · by_cases hc : σ ∈ S.cells
    · rcases d.mem_cells_of_mem_ear_vertexSet h hc with rfl | rfl
      · exact d.sub_parent_of_mem_cells₁ d.source_mem_cells₁
      · exact d.sub_parent_of_mem_cells₁ d.target_mem_cells₁
    · rw [d.parent_of_mem_newCells (Or.inl (Or.inl ⟨h, by
        rintro (rfl | rfl)
        exacts [hc d.source_mem_cells, hc d.target_mem_cells]⟩))]
      exact hS.sub_refl d.face_mem_cells
  · rw [d.parent_of_mem_newCells (Or.inl (Or.inr h))]; exact hS.sub_refl d.face_mem_cells
theorem sub_parent (hS : S.CombInvariants) {σ τ : γ} (h : (S.splitFace d).sub σ τ) :
    S.sub (d.parent σ) (d.parent τ) := by
  rcases h with ⟨hσ, hτ, -, -, h⟩ | ⟨rfl, hσ⟩ | h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [d.parent_of_notMem_newCells hσ, d.parent_of_notMem_newCells hτ]; exact h
  · rw [d.parent_of_mem_newCells hσ]; exact hS.sub_refl d.face_mem_cells
  · rw [d.parent_of_mem_newCells (Or.inl (Or.inr h.edge_mem))]
    exact d.sub_parent_of_mem_earCells hS (Or.inl h.vertex_mem)
  · rw [d.parent_of_mem_newCells d.face₁_mem_newCells]
    rcases h with rfl | h | h
    · rw [d.parent_of_mem_newCells d.face₁_mem_newCells]; exact hS.sub_refl d.face_mem_cells
    · exact d.sub_parent_of_mem_earCells hS h
    · exact d.sub_parent_of_mem_cells₁ h
  · rw [d.parent_of_mem_newCells d.face₂_mem_newCells]
    rcases h with rfl | h | h
    · rw [d.parent_of_mem_newCells d.face₂_mem_newCells]; exact hS.sub_refl d.face_mem_cells
    · exact d.sub_parent_of_mem_earCells hS h
    · exact d.sub_parent_of_mem_cells₂ h
end SplitData
theorem _root_.Schoenflies.GeneratedStructure.combInvariants {S₀ S : CellStructure γ}
    (h : GeneratedStructure S₀ S) (h₀ : S₀.CombInvariants) : S.CombInvariants := by
  induction h with
  | base => exact h₀
  | subdivideEdge _ d ih => exact d.combInvariants ih
  | splitFace _ d ih => exact d.combInvariants ih
theorem _root_.Schoenflies.GeneratedStructure.trans {S₀ S₁ S₂ : CellStructure γ}
    (h₁ : GeneratedStructure S₀ S₁) (h₂ : GeneratedStructure S₁ S₂) :
    GeneratedStructure S₀ S₂ := by
  induction h₂ with
  | base => exact h₁
  | subdivideEdge _ d ih => exact ih.subdivideEdge d
  | splitFace _ d ih => exact ih.splitFace d
theorem sub_parent_comp {S : CellStructure γ} (hS : S.CombInvariants) (d₁ : S.SubdivData)
    (d₂ : (S.subdivideEdge d₁).SplitData) {σ τ : γ}
    (h : ((S.subdivideEdge d₁).splitFace d₂).sub σ τ) :
    S.sub (d₁.parent (d₂.parent σ)) (d₁.parent (d₂.parent τ)) :=
  d₁.sub_parent hS (d₂.sub_parent (d₁.combInvariants hS) h)
namespace Realization
public structure IsCellDecomposition {S : CellStructure γ} (R : S.Realization) (D : Set Plane) :
    Prop where
  nonempty : ∀ ⦃σ⦄, σ ∈ S.cells → (R.cell σ).Nonempty
  disjoint : ∀ ⦃σ τ⦄, σ ∈ S.cells → τ ∈ S.cells → σ ≠ τ → Disjoint (R.cell σ) (R.cell τ)
  iUnion_eq : ⋃ σ ∈ S.cells, R.cell σ = D
  closure_eq : ∀ ⦃τ⦄, τ ∈ S.cells →
    closure (R.cell τ) = ⋃ σ ∈ {σ | σ ∈ S.cells ∧ S.sub σ τ}, R.cell σ
namespace IsCellDecomposition
variable {S : CellStructure γ} {R : S.Realization} {D : Set Plane} {σ τ ρ : γ}
theorem subset_closure (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells)
    (hsub : S.sub σ τ) : R.cell σ ⊆ closure (R.cell τ) := by
  rw [h.closure_eq hτ]
  exact Set.subset_biUnion_of_mem (u := fun ρ => R.cell ρ) (show σ ∈ _ from ⟨hσ, hsub⟩)
theorem sub_of_mem (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells)
    {z : Plane} (hzσ : z ∈ R.cell σ) (hzτ : z ∈ closure (R.cell τ)) : S.sub σ τ := by
  rw [h.closure_eq hτ] at hzτ
  obtain ⟨ρ, hρ, hzρ⟩ := Set.mem_iUnion₂.1 hzτ
  by_cases hne : σ = ρ
  · exact hne ▸ hρ.2
  · exact absurd hzρ (Set.disjoint_left.1 (h.disjoint hσ hρ.1 hne) hzσ)
theorem sub_of_subset_closure (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hτ : τ ∈ S.cells) (hsub : R.cell σ ⊆ closure (R.cell τ)) : S.sub σ τ := by
  obtain ⟨z, hz⟩ := h.nonempty hσ
  exact h.sub_of_mem hσ hτ hz (hsub hz)
theorem sub_iff_subset_closure (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hτ : τ ∈ S.cells) : S.sub σ τ ↔ R.cell σ ⊆ closure (R.cell τ) :=
  ⟨h.subset_closure hσ hτ, h.sub_of_subset_closure hσ hτ⟩
theorem frontier_property (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells) :
    R.cell σ ⊆ closure (R.cell τ) ∨ Disjoint (R.cell σ) (closure (R.cell τ)) := by
  by_cases hd : Disjoint (R.cell σ) (closure (R.cell τ))
  · exact Or.inr hd
  · refine Or.inl (h.subset_closure hσ hτ ?_)
    rw [Set.not_disjoint_iff] at hd
    obtain ⟨z, hzσ, hzτ⟩ := hd
    exact h.sub_of_mem hσ hτ hzσ hzτ
theorem sub_refl (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) : S.sub σ σ :=
  h.sub_of_subset_closure hσ hσ _root_.subset_closure
theorem sub_trans (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells)
    (hρ : ρ ∈ S.cells) (h₁ : S.sub σ τ) (h₂ : S.sub τ ρ) : S.sub σ ρ := by
  refine h.sub_of_subset_closure hσ hρ ((h.subset_closure hσ hτ h₁).trans ?_)
  simpa using closure_mono (h.subset_closure hτ hρ h₂)
theorem face_eq (h : R.IsCellDecomposition D) {F T : γ} (hF : F ∈ S.faces) (hT : T ∈ S.faces)
    (hopen : IsOpen (R.cell F)) (hsub : R.cell F ⊆ closure (R.cell T)) : F = T := by
  by_contra hne
  obtain ⟨z, hz⟩ := h.nonempty (S.mem_cells_of_mem_faces hF)
  obtain ⟨w, hwF, hwT⟩ := mem_closure_iff.1 (hsub hz) (R.cell F) hopen hz
  exact Set.disjoint_left.1
    (h.disjoint (S.mem_cells_of_mem_faces hF) (S.mem_cells_of_mem_faces hT) hne) hwF hwT
end IsCellDecomposition
end Realization
theorem subset_closure_congr {S : CellStructure γ} {R₁ R₂ : S.Realization} {D₁ D₂ : Set Plane}
    (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂) {σ τ : γ}
    (hσ : σ ∈ S.cells) (hτ : τ ∈ S.cells) :
    (R₁.cell σ ⊆ closure (R₁.cell τ) ↔ R₂.cell σ ⊆ closure (R₂.cell τ)) ∧
      (S.sub σ τ ↔ R₁.cell σ ⊆ closure (R₁.cell τ)) ∧
      (S.sub σ τ ↔ R₂.cell σ ⊆ closure (R₂.cell τ)) :=
  ⟨(h₁.sub_iff_subset_closure hσ hτ).symm.trans (h₂.sub_iff_subset_closure hσ hτ),
    h₁.sub_iff_subset_closure hσ hτ, h₂.sub_iff_subset_closure hσ hτ⟩
namespace SubdivData
variable {S : CellStructure γ} {d : S.SubdivData}
public structure IsRefinement (d : S.SubdivData) (R : S.Realization)
    (R' : (S.subdivideEdge d).Realization) : Prop where
  cell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ d.edge → R'.cell σ = R.cell σ
  cell_edge : R.cell d.edge = R'.cell d.newEdge₁ ∪ R'.cell d.newVertex ∪ R'.cell d.newEdge₂
  nonempty : ∀ ⦃σ⦄, σ ∈ d.newCells → (R'.cell σ).Nonempty
  disjoint : ∀ ⦃σ τ⦄, σ ∈ d.newCells → τ ∈ d.newCells → σ ≠ τ → Disjoint (R'.cell σ) (R'.cell τ)
  closure_newVertex : closure (R'.cell d.newVertex) = R'.cell d.newVertex
  closure_newEdge₁ : closure (R'.cell d.newEdge₁) =
    R'.cell d.newEdge₁ ∪ R'.cell d.newVertex ∪ R.cell d.left
  closure_newEdge₂ : closure (R'.cell d.newEdge₂) =
    R'.cell d.newEdge₂ ∪ R'.cell d.newVertex ∪ R.cell d.right
theorem subRel_newVertex_iff (hS : S.CombInvariants) (d : S.SubdivData) {σ : γ} :
    d.subRel σ d.newVertex ↔ σ = d.newVertex := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨h.trans rfl, Or.inl h⟩)⟩
  rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
  · exact absurd (Or.inl rfl) h
  · exact h
  · exact absurd h d.newVertex_ne₁
  · exact absurd h d.newVertex_ne₂
  · exact absurd h d.newVertex_ne₁
  · exact absurd h d.newVertex_ne₂
  · exact absurd (hS.sub_mem_right h) d.newVertex_notMem
theorem subRel_newEdge₁_iff (hS : S.CombInvariants) (d : S.SubdivData) {σ : γ} :
    d.subRel σ d.newEdge₁ ↔ (σ = d.newEdge₁ ∨ σ = d.newVertex ∨ σ = d.left) := by
  constructor
  · intro h
    rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact absurd (Or.inr (Or.inl rfl)) h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h d.newEdge_ne
    · exact absurd (hS.sub_mem_right h) d.newEdge₁_notMem
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
theorem subRel_newEdge₂_iff (hS : S.CombInvariants) (d : S.SubdivData) {σ : γ} :
    d.subRel σ d.newEdge₂ ↔ (σ = d.newEdge₂ ∨ σ = d.newVertex ∨ σ = d.right) := by
  constructor
  · intro h
    rcases h with ⟨-, h, -, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd (Or.inr (Or.inr rfl)) h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h d.newEdge_ne.symm
    · exact Or.inr (Or.inr h)
    · exact absurd (hS.sub_mem_right h) d.newEdge₂_notMem
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
namespace IsRefinement
variable {R : S.Realization} {R' : (S.subdivideEdge d).Realization} {D : Set Plane}
theorem cell_subset_edge (href : d.IsRefinement R R') {σ : γ} (hσ : σ ∈ d.newCells) :
    R'.cell σ ⊆ R.cell d.edge := by
  rw [href.cell_edge]
  rcases hσ with rfl | rfl | rfl
  · exact fun _ hz => Or.inl (Or.inr hz)
  · exact fun _ hz => Or.inl (Or.inl hz)
  · exact fun _ hz => Or.inr hz
theorem isCellDecomposition (hS : S.CombInvariants) (href : d.IsRefinement R R')
    (h : R.IsCellDecomposition D) : R'.IsCellDecomposition D where
  nonempty := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσc, hσe⟩ | hσn
    · rw [href.cell_eq hσc hσe]; exact h.nonempty hσc
    · exact href.nonempty hσn
  disjoint := by
    intro σ τ hσ hτ hne
    rw [subdivideEdge_cells] at hσ hτ
    rcases hσ with ⟨hσc, hσe⟩ | hσn <;> rcases hτ with ⟨hτc, hτe⟩ | hτn
    · rw [href.cell_eq hσc hσe, href.cell_eq hτc hτe]; exact h.disjoint hσc hτc hne
    · rw [href.cell_eq hσc hσe]
      exact (h.disjoint hσc d.edge_mem_cells hσe).mono_right (href.cell_subset_edge hτn)
    · rw [href.cell_eq hτc hτe]
      exact (h.disjoint d.edge_mem_cells hτc (Ne.symm hτe)).mono_left
        (href.cell_subset_edge hσn)
    · exact href.disjoint hσn hτn hne
  iUnion_eq := by
    rw [← h.iUnion_eq]
    ext z
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨σ, hσ, hz⟩
      rw [subdivideEdge_cells] at hσ
      rcases hσ with ⟨hσc, hσe⟩ | hσn
      · exact ⟨σ, hσc, by rwa [href.cell_eq hσc hσe] at hz⟩
      · exact ⟨d.edge, d.edge_mem_cells, href.cell_subset_edge hσn hz⟩
    · rintro ⟨σ, hσ, hz⟩
      by_cases hσe : σ = d.edge
      · subst hσe
        rw [href.cell_edge] at hz
        rcases hz with hz | hz
        · rcases hz with hz | hz
          · exact ⟨d.newEdge₁, d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl)), hz⟩
          · exact ⟨d.newVertex, d.mem_subdivideEdge_cells_of_new (Or.inl rfl), hz⟩
        · exact ⟨d.newEdge₂, d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl)), hz⟩
      · exact ⟨σ, d.mem_subdivideEdge_cells_of_old hσ hσe, by rwa [href.cell_eq hσ hσe]⟩
  closure_eq := by
    intro τ hτ
    rw [subdivideEdge_cells] at hτ
    ext z
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    rcases hτ with ⟨hτc, hτe⟩ | hτn
    ·
      rw [href.cell_eq hτc hτe, h.closure_eq hτc]
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      constructor
      · rintro ⟨σ, ⟨hσc, hσsub⟩, hz⟩
        by_cases hσe : σ = d.edge
        · subst hσe
          rw [href.cell_edge] at hz
          have hnew : ∀ ρ ∈ d.newCells, ((S.subdivideEdge d).sub ρ τ) := fun ρ hρ =>
            (d.newCells_subRel_iff hρ hτc).2 ⟨hτe, hσsub⟩
          rcases hz with hz | hz
          · rcases hz with hz | hz
            · exact ⟨d.newEdge₁, ⟨d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl)),
                hnew _ (Or.inr (Or.inl rfl))⟩, hz⟩
            · exact ⟨d.newVertex, ⟨d.mem_subdivideEdge_cells_of_new (Or.inl rfl),
                hnew _ (Or.inl rfl)⟩, hz⟩
          · exact ⟨d.newEdge₂, ⟨d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl)),
              hnew _ (Or.inr (Or.inr rfl))⟩, hz⟩
        · exact ⟨σ, ⟨d.mem_subdivideEdge_cells_of_old hσc hσe,
            d.subRel_of_old hσc hτc hσe hτe hσsub⟩, by rwa [href.cell_eq hσc hσe]⟩
      · rintro ⟨σ, ⟨hσ, hσsub⟩, hz⟩
        rw [subdivideEdge_cells] at hσ
        rcases hσ with ⟨hσc, hσe⟩ | hσn
        · exact ⟨σ, ⟨hσc, (d.old_subRel_iff hσc hτc hσe hτe).1 hσsub⟩,
            by rwa [href.cell_eq hσc hσe] at hz⟩
        · exact ⟨d.edge, ⟨d.edge_mem_cells, ((d.newCells_subRel_iff hσn hτc).1 hσsub).2⟩,
            href.cell_subset_edge hσn hz⟩
    ·
      have hleft : d.left ∈ (S.subdivideEdge d).cells :=
        d.mem_subdivideEdge_cells_of_old d.left_mem_cells d.left_ne_edge
      have hright : d.right ∈ (S.subdivideEdge d).cells :=
        d.mem_subdivideEdge_cells_of_old d.right_mem_cells d.right_ne_edge
      rcases hτn with rfl | rfl | rfl
      · rw [href.closure_newVertex]
        refine ⟨fun hz => ⟨d.newVertex, ⟨d.mem_subdivideEdge_cells_of_new (Or.inl rfl),
          (d.subRel_newVertex_iff hS).2 rfl⟩, hz⟩, ?_⟩
        rintro ⟨σ, ⟨-, hσsub⟩, hz⟩
        rwa [(d.subRel_newVertex_iff hS).1 hσsub] at hz
      · rw [href.closure_newEdge₁, ← href.cell_eq d.left_mem_cells d.left_ne_edge]
        constructor
        · rintro (hz | hz)
          · rcases hz with hz | hz
            · exact ⟨d.newEdge₁, ⟨d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inl rfl)),
                (d.subRel_newEdge₁_iff hS).2 (Or.inl rfl)⟩, hz⟩
            · exact ⟨d.newVertex, ⟨d.mem_subdivideEdge_cells_of_new (Or.inl rfl),
                (d.subRel_newEdge₁_iff hS).2 (Or.inr (Or.inl rfl))⟩, hz⟩
          · exact ⟨d.left, ⟨hleft, (d.subRel_newEdge₁_iff hS).2 (Or.inr (Or.inr rfl))⟩, hz⟩
        · rintro ⟨σ, ⟨-, hσsub⟩, hz⟩
          rcases (d.subRel_newEdge₁_iff hS).1 hσsub with rfl | rfl | rfl
          · exact Or.inl (Or.inl hz)
          · exact Or.inl (Or.inr hz)
          · exact Or.inr hz
      · rw [href.closure_newEdge₂, ← href.cell_eq d.right_mem_cells d.right_ne_edge]
        constructor
        · rintro (hz | hz)
          · rcases hz with hz | hz
            · exact ⟨d.newEdge₂, ⟨d.mem_subdivideEdge_cells_of_new (Or.inr (Or.inr rfl)),
                (d.subRel_newEdge₂_iff hS).2 (Or.inl rfl)⟩, hz⟩
            · exact ⟨d.newVertex, ⟨d.mem_subdivideEdge_cells_of_new (Or.inl rfl),
                (d.subRel_newEdge₂_iff hS).2 (Or.inr (Or.inl rfl))⟩, hz⟩
          · exact ⟨d.right, ⟨hright, (d.subRel_newEdge₂_iff hS).2 (Or.inr (Or.inr rfl))⟩, hz⟩
        · rintro ⟨σ, ⟨-, hσsub⟩, hz⟩
          rcases (d.subRel_newEdge₂_iff hS).1 hσsub with rfl | rfl | rfl
          · exact Or.inl (Or.inl hz)
          · exact Or.inl (Or.inr hz)
          · exact Or.inr hz
end IsRefinement
end SubdivData
end CellStructure
variable {C P A₁ A₂ : Set Plane} {p q : Plane}
theorem IsCrosscut.inside_inter (h : IsCrosscut C P p q) : inside C ∩ P = P \ {p, q} := by
  refine Set.Subset.antisymm (fun z hz => ⟨hz.2, fun hzpq => ?_⟩) fun z hz =>
    ⟨h.sdiff_subset hz, hz.1⟩
  rcases hzpq with rfl | rfl
  exacts [inside_subset_compl hz.1 h.left_mem, inside_subset_compl hz.1 h.right_mem]
theorem IsCrosscut.inside_eq_split (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    inside C = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∪ (P \ {p, q}) := by
  conv_lhs => rw [← Set.sdiff_union_inter (inside C) P]
  rw [h.inside_diff_eq hjordan hcut hcollars, h.inside_inter]
theorem IsCrosscut.disjoint_side_crosscut
    (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂) :
    Disjoint (inside (A₁ ∪ P)) (P \ {p, q}) :=
  Set.disjoint_left.2 fun _ hz hz' => (h.side_subset hjordan hcut hz).2 hz'.1
theorem crosscut_cell_partition (hjordan : ∀ S : Set Plane, IsJordanCurve S → IsSeparating S)
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hcollars : HasArcCollars (inside C) P) :
    inside C = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∪ (P \ {p, q}) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      Disjoint (inside (A₁ ∪ P)) (P \ {p, q}) ∧
      Disjoint (inside (A₂ ∪ P)) (P \ {p, q}) ∧
      IsOpen (inside (A₁ ∪ P)) ∧ IsOpen (inside (A₂ ∪ P)) ∧
      (inside (A₁ ∪ P)).Nonempty ∧ (inside (A₂ ∪ P)).Nonempty ∧
      closure (inside (A₁ ∪ P)) = inside (A₁ ∪ P) ∪ (A₁ ∪ P) ∧
      closure (inside (A₂ ∪ P)) = inside (A₂ ∪ P) ∪ (A₂ ∪ P) :=
  ⟨h.inside_eq_split hjordan hcut hcollars, h.disjoint_sides hjordan hcut,
    h.disjoint_side_crosscut hjordan hcut, h.disjoint_side_crosscut hjordan hcut.symm,
    h.isOpen_side hjordan hcut, h.isOpen_side hjordan hcut.symm,
    h.side_nonempty hjordan hcut, h.side_nonempty hjordan hcut.symm,
    h.closure_side hjordan hcut, h.closure_side hjordan hcut.symm⟩
end Schoenflies
end


-- === MOD: Schoenflies.BoundaryCycles ===
section
open Set
open scoped Graph
namespace Schoenflies
namespace CellStructure
variable {γ : Type*}
public structure FaceCycle (S : CellStructure γ) (F : γ) where
  face_mem : F ∈ S.faces
  edge : γ
  source : γ
  target : γ
  walk : List γ
  boundary_eq : S.boundary F = edge :: walk
  isCycle : S.skel.IsCycleThrough edge source target walk
  sub_face : ∀ ⦃σ⦄, S.sub σ F ↔
    σ = F ∨ σ ∈ S.pathCells target (edge :: walk)
public structure BoundaryPaths (S : CellStructure γ) (F a b : γ) where
  path₁ : List γ
  path₂ : List γ
  isPath₁ : S.skel.IsPath a path₁ b
  isPath₂ : S.skel.IsPath a path₂ b
  sub_face : ∀ ⦃σ⦄, S.sub σ F ↔
    σ = F ∨ σ ∈ S.pathCells a path₁ ∪ S.pathCells a path₂
  paths_meet : S.pathCells a path₁ ∩ S.pathCells a path₂ = {a, b}
public structure BoundaryCycles (S : CellStructure γ) : Prop where
  cycle : ∀ F, F ∈ S.faces → Nonempty (S.FaceCycle F)
namespace BoundaryCycles
variable {S : CellStructure γ}
public noncomputable def faceCycle (h : S.BoundaryCycles) (F : γ) (hF : F ∈ S.faces) :
    S.FaceCycle F :=
  Classical.choice (h.cycle F hF)
end BoundaryCycles
namespace FaceCycle
variable {S : CellStructure γ} {F : γ}
theorem isWalk (h : S.FaceCycle F) : S.skel.IsWalk h.target (S.boundary F) h.target := by
  rw [h.boundary_eq]
  exact .cons h.isCycle.isLink.symm h.isCycle.isPath.isWalk
theorem sub_of_mem_pathCells (h : S.FaceCycle F) {σ : γ}
    (hσ : σ ∈ S.pathCells h.target (h.edge :: h.walk)) : S.sub σ F :=
  h.sub_face.2 (Or.inr hσ)
theorem pathCells_append {u w v : γ} {W₁ W₂ : List γ}
    (h₁ : S.skel.IsWalk u W₁ w) (h₂ : S.skel.IsWalk w W₂ v) :
    S.pathCells u (W₁ ++ W₂) = S.pathCells u W₁ ∪ S.pathCells w W₂ := by
  apply Set.Subset.antisymm
  · rintro σ (hσ | hσ)
    · rcases List.mem_append.1 hσ with hσ | hσ
      · exact Or.inl (Or.inl hσ)
      · exact Or.inr (Or.inl hσ)
    · rcases Graph.walkVertices_append_subset hσ with hσ | hσ
      · exact Or.inl (Or.inr hσ)
      · exact Or.inr (Or.inr hσ)
  · rintro σ (hσ | hσ)
    · rcases hσ with hσ | hσ
      · exact Or.inl (List.mem_append_left W₂ hσ)
      · exact Or.inr (Graph.walkVertices_mono (List.subset_append_left W₁ W₂) hσ)
    · rcases hσ with hσ | hσ
      · exact Or.inl (List.mem_append_right W₁ hσ)
      · rcases Graph.mem_walkVertices_iff.1 hσ with rfl | hcov
        · exact Or.inr
            (Graph.walkVertices_mono (List.subset_append_left W₁ W₂)
              h₁.target_mem_walkVertices)
        · exact Or.inr (Graph.mem_walkVertices_of_mem_covered
            (Graph.coveredVertices_append.symm ▸ Or.inr hcov))
theorem pathCells_reverse {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    S.pathCells v W.reverse = S.pathCells u W := by
  rw [CellStructure.pathCells, CellStructure.pathCells, h.reverse_walkVertices]
  simp
theorem pathCells_eq_of_perm {u₁ v₁ u₂ v₂ : γ} {W₁ W₂ : List γ}
    (h₁ : S.skel.IsWalk u₁ W₁ v₁) (h₂ : S.skel.IsWalk u₂ W₂ v₂)
    (hp : W₁.Perm W₂) (hne₁ : W₁ ≠ []) (hne₂ : W₂ ≠ []) :
    S.pathCells u₁ W₁ = S.pathCells u₂ W₂ := by
  rw [CellStructure.pathCells, CellStructure.pathCells,
    h₁.walkVertices_eq_covered hne₁, h₂.walkVertices_eq_covered hne₂]
  ext σ
  simp only [Set.mem_union, Set.mem_setOf_eq, Graph.mem_coveredVertices_iff]
  constructor
  · rintro (hσ | ⟨e, he, hi⟩)
    · exact Or.inl (hp.mem_iff.1 hσ)
    · exact Or.inr ⟨e, hp.mem_iff.1 he, hi⟩
  · rintro (hσ | ⟨e, he, hi⟩)
    · exact Or.inl (hp.mem_iff.2 hσ)
    · exact Or.inr ⟨e, hp.mem_iff.2 he, hi⟩
theorem mem_walk_of_vertex_sub (h : S.FaceCycle F) {a : γ} (ha : a ∈ V(S.skel))
    (haF : S.sub a F) : a ∈ S.skel.walkVertices h.source h.walk := by
  rcases h.sub_face.1 haF with rfl | haC
  · exact absurd ha (Set.disjoint_left.1 S.disjoint_faces_vertexSet h.face_mem)
  rcases haC with haE | haV
  · have hclosed : S.skel.IsWalk h.target (h.edge :: h.walk) h.target :=
      .cons h.isCycle.isLink.symm h.isCycle.isPath.isWalk
    exact (Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet ha (hclosed.edge_mem haE)).elim
  · rcases Graph.mem_walkVertices_cons h.isCycle.isLink.symm haV with rfl | haW
    · exact h.isCycle.isPath.target_mem_walkVertices
    · exact haW
theorem boundaryPaths (h : S.FaceCycle F) {a b : γ} (ha : a ∈ V(S.skel))
    (hb : b ∈ V(S.skel)) (haF : S.sub a F) (hbF : S.sub b F) (hab : a ≠ b) :
    Nonempty (S.BoundaryPaths F a b) := by
  have haW := h.mem_walk_of_vertex_sub ha haF
  have hbW := h.mem_walk_of_vertex_sub hb hbF
  obtain ⟨D₁, D₂, h₁, h₂, hperm, hmeet⟩ :=
    h.isCycle.split_at haW hbW hab
  have hnodup : (h.edge :: h.walk).Nodup :=
    List.nodup_cons.2 ⟨h.isCycle.notMem, h.isCycle.isPath.nodup⟩
  have hdisj : ∀ g ∈ D₁, g ∉ D₂ := fun g hg₁ hg₂ =>
    (List.nodup_append.1 (hperm.nodup_iff.2 hnodup)).2.2 g hg₁ g hg₂ rfl
  have hclosed : S.skel.IsWalk h.target (h.edge :: h.walk) h.target :=
    .cons h.isCycle.isLink.symm h.isCycle.isPath.isWalk
  have hcarrier : S.pathCells a D₁ ∪ S.pathCells a D₂.reverse =
      S.pathCells h.target (h.edge :: h.walk) := by
    calc
      S.pathCells a D₁ ∪ S.pathCells a D₂.reverse =
          S.pathCells a D₁ ∪ S.pathCells b D₂ := by
            rw [pathCells_reverse h₂.isWalk]
      _ = S.pathCells a (D₁ ++ D₂) := (pathCells_append h₁.isWalk h₂.isWalk).symm
      _ = S.pathCells h.target (h.edge :: h.walk) :=
        pathCells_eq_of_perm (h₁.isWalk.append h₂.isWalk) hclosed hperm
          (List.append_ne_nil_of_left_ne_nil (h₁.ne_nil hab) D₂) (by simp)
  have hinter : S.pathCells a D₁ ∩ S.pathCells a D₂.reverse = {a, b} := by
    apply Set.Subset.antisymm
    · rintro σ ⟨hσ₁, hσ₂⟩
      have hσ₂' : σ ∈ S.pathCells b D₂ := by
        rw [← pathCells_reverse h₂.isWalk]
        exact hσ₂
      rcases hσ₁ with he₁ | hv₁
      · rcases hσ₂' with he₂ | hv₂
        · exact (hdisj σ he₁ he₂).elim
        · exact (Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet
            (h₂.isWalk.walkVertices_subset hv₂) (h₁.edge_mem he₁)).elim
      · rcases hσ₂' with he₂ | hv₂
        · exact (Set.disjoint_left.1 S.disjoint_vertexSet_edgeSet
            (h₁.isWalk.walkVertices_subset hv₁) (h₂.edge_mem he₂)).elim
        · exact hmeet σ hv₁ hv₂
    · rintro σ (rfl | rfl)
      · exact ⟨Or.inr Graph.mem_walkVertices_self, Or.inr Graph.mem_walkVertices_self⟩
      · exact ⟨Or.inr h₁.target_mem_walkVertices,
          Or.inr h₂.reverse.target_mem_walkVertices⟩
  exact ⟨{
    path₁ := D₁
    path₂ := D₂.reverse
    isPath₁ := h₁
    isPath₂ := h₂.reverse
    sub_face := by intro σ; rw [h.sub_face, hcarrier]
    paths_meet := hinter
  }⟩
end FaceCycle
namespace BoundaryCycles
variable {S : CellStructure γ}
public noncomputable def boundaryPaths (h : S.BoundaryCycles) (F : γ) (hF : F ∈ S.faces)
    (a b : γ) (ha : a ∈ V(S.skel)) (hb : b ∈ V(S.skel))
    (haF : S.sub a F) (hbF : S.sub b F) (hab : a ≠ b) : S.BoundaryPaths F a b :=
  Classical.choice ((h.faceCycle F hF).boundaryPaths ha hb haF hbF hab)
end BoundaryCycles
end CellStructure
end Schoenflies
end


-- === MOD: Schoenflies.RefinementStars ===
section
open Set Metric Bornology
open scoped Graph
namespace Schoenflies
namespace CellStructure
variable {γ : Type*} {S : CellStructure γ}
theorem finite_cells (S : CellStructure γ) : S.cells.Finite :=
  (S.finite_vertexSet.union S.finite_edgeSet).union S.finite_faces
namespace Realization
variable {R : S.Realization} {D : Set Plane} {σ τ ρ : γ} {x y z : Plane}
theorem mem_star_iff : y ∈ R.star σ ↔ ∃ τ, S.sub σ τ ∧ y ∈ closure (R.cell τ) := by
  simp only [star, Set.mem_iUnion, mem_supercells, exists_prop]
theorem closure_cell_subset_star (h : S.sub σ τ) : closure (R.cell τ) ⊆ R.star σ := fun _ hz =>
  mem_star_iff.2 ⟨τ, h, hz⟩
theorem finite_supercells (hS : S.CombInvariants) (σ : γ) : (S.supercells σ).Finite :=
  S.finite_cells.subset fun _ hτ => hS.sub_mem_right hτ
theorem isClosed_star (hS : S.CombInvariants) : IsClosed (R.star σ) :=
  (finite_supercells hS σ).isClosed_biUnion fun _ _ => isClosed_closure
open scoped Classical in
public noncomputable def carrier [Nonempty γ] (R : S.Realization) (x : Plane) : γ :=
  if h : ∃ σ, σ ∈ S.cells ∧ x ∈ R.cell σ then h.choose else Classical.arbitrary γ
theorem carrier_spec [Nonempty γ] (R : S.Realization) (x : Plane)
    (h : ∃ σ, σ ∈ S.cells ∧ x ∈ R.cell σ) :
    R.carrier x ∈ S.cells ∧ x ∈ R.cell (R.carrier x) := by
  rw [carrier, dif_pos h]
  exact h.choose_spec
namespace IsCellDecomposition
variable {R : S.Realization} {D : Set Plane} {σ τ ρ : γ} {x y z : Plane}
theorem cell_subset_domain (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) : R.cell σ ⊆ D := by
  rw [← h.iUnion_eq]
  exact Set.subset_biUnion_of_mem hσ
theorem exists_cell (h : R.IsCellDecomposition D) (hx : x ∈ D) :
    ∃ σ, σ ∈ S.cells ∧ x ∈ R.cell σ := by
  rw [← h.iUnion_eq] at hx
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.1 hx
  exact ⟨σ, hσ, hxσ⟩
theorem mem_cells_carrier [Nonempty γ] (h : R.IsCellDecomposition D) (hx : x ∈ D) :
    R.carrier x ∈ S.cells := (R.carrier_spec x (h.exists_cell hx)).1
theorem mem_cell_carrier [Nonempty γ] (h : R.IsCellDecomposition D) (hx : x ∈ D) :
    x ∈ R.cell (R.carrier x) := (R.carrier_spec x (h.exists_cell hx)).2
theorem carrier_eq [Nonempty γ] (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells)
    (hx : x ∈ R.cell σ) : R.carrier x = σ := by
  have hxD : x ∈ D := h.cell_subset_domain hσ hx
  by_contra hne
  exact Set.disjoint_left.1 (h.disjoint (h.mem_cells_carrier hxD) hσ hne)
    (h.mem_cell_carrier hxD) hx
theorem mem_star_carrier [Nonempty γ] (h : R.IsCellDecomposition D) (hx : x ∈ D) :
    x ∈ R.star (R.carrier x) :=
  closure_cell_subset_star (h.sub_refl (h.mem_cells_carrier hx))
    (_root_.subset_closure (h.mem_cell_carrier hx))
theorem star_nonempty (h : R.IsCellDecomposition D) (hσ : σ ∈ S.cells) : (R.star σ).Nonempty := by
  obtain ⟨z, hz⟩ := h.nonempty hσ
  exact ⟨z, closure_cell_subset_star (h.sub_refl hσ) (_root_.subset_closure hz)⟩
theorem star_subset_closure_domain (h : R.IsCellDecomposition D) (hS : S.CombInvariants) :
    R.star σ ⊆ closure D := by
  intro y hy
  obtain ⟨τ, hτ, hyτ⟩ := mem_star_iff.1 hy
  exact closure_mono (h.cell_subset_domain (hS.sub_mem_right hτ)) hyτ
theorem isBounded_star (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hD : IsBounded D) : IsBounded (R.star σ) :=
  hD.closure.subset (h.star_subset_closure_domain hS)
theorem isCompact_star (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hD : IsBounded D) : IsCompact (R.star σ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_star hS) (h.isBounded_star hS hD)
theorem star_anti_of_sub (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hσ : σ ∈ S.cells) (hρ : ρ ∈ S.cells) (hsub : S.sub σ ρ) : R.star ρ ⊆ R.star σ := by
  intro y hy
  obtain ⟨τ, hτ, hyτ⟩ := mem_star_iff.1 hy
  exact mem_star_iff.2 ⟨τ, h.sub_trans hσ hρ (hS.sub_mem_right hτ) hsub hτ, hyτ⟩
end IsCellDecomposition
public structure Refines {S' S : CellStructure γ} (R' : S'.Realization) (R : S.Realization)
    (par : γ → γ) : Prop where
  parent_mem_cells : ∀ ⦃σ⦄, σ ∈ S'.cells → par σ ∈ S.cells
  parent_mem_faces : ∀ ⦃F⦄, F ∈ S'.faces → par F ∈ S.faces
  sub_parent : ∀ ⦃σ τ⦄, S'.sub σ τ → S.sub (par σ) (par τ)
  cell_subset : ∀ ⦃σ⦄, σ ∈ S'.cells → R'.cell σ ⊆ R.cell (par σ)
namespace Refines
variable {S' S'' : CellStructure γ} {R : S.Realization} {R' : S'.Realization}
  {R'' : S''.Realization} {par par' : γ → γ}
theorem refl (R : S.Realization) : R.Refines R id where
  parent_mem_cells := fun _ hσ => hσ
  parent_mem_faces := fun _ hF => hF
  sub_parent := fun _ _ h => h
  cell_subset := fun _ _ => subset_rfl
theorem trans (h' : R''.Refines R' par') (h : R'.Refines R par) : R''.Refines R (par ∘ par') where
  parent_mem_cells := fun _ hσ => h.parent_mem_cells (h'.parent_mem_cells hσ)
  parent_mem_faces := fun _ hF => h.parent_mem_faces (h'.parent_mem_faces hF)
  sub_parent := fun _ _ hst => h.sub_parent (h'.sub_parent hst)
  cell_subset := fun _ hσ => (h'.cell_subset hσ).trans (h.cell_subset (h'.parent_mem_cells hσ))
theorem closure_cell_subset (h : R'.Refines R par) {σ : γ} (hσ : σ ∈ S'.cells) :
    closure (R'.cell σ) ⊆ closure (R.cell (par σ)) :=
  closure_mono (h.cell_subset hσ)
theorem parent_carrier [Nonempty γ] (href : R'.Refines R par) (h : R.IsCellDecomposition D)
    {D' : Set Plane} (h' : R'.IsCellDecomposition D') {x : Plane} (hx : x ∈ D') :
    par (R'.carrier x) = R.carrier x :=
  (h.carrier_eq (href.parent_mem_cells (h'.mem_cells_carrier hx))
    (href.cell_subset (h'.mem_cells_carrier hx) (h'.mem_cell_carrier hx))).symm
theorem star_subset (href : R'.Refines R par) (hS' : S'.CombInvariants) {σ : γ} :
    R'.star σ ⊆ R.star (par σ) := by
  intro y hy
  obtain ⟨τ, hτ, hyτ⟩ := mem_star_iff.1 hy
  exact closure_cell_subset_star (href.sub_parent hτ)
    (href.closure_cell_subset (hS'.sub_mem_right hτ) hyτ)
theorem star_carrier_subset [Nonempty γ] (href : R'.Refines R par) (hS' : S'.CombInvariants)
    (h : R.IsCellDecomposition D) {D' : Set Plane} (h' : R'.IsCellDecomposition D') {x : Plane} (hx : x ∈ D') :
    R'.star (R'.carrier x) ⊆ R.star (R.carrier x) := by
  rw [← href.parent_carrier h h' hx]
  exact href.star_subset hS'
end Refines
namespace Refines
variable {S' : CellStructure γ} {R₁ R₂ : S.Realization} {R₁' R₂' : S'.Realization} {par : γ → γ}
  {D₁ D₂ D₁' D₂' : Set Plane}
theorem carrier_congr [Nonempty γ] (h₁ : R₁'.Refines R₁ par) (h₂ : R₂'.Refines R₂ par)
    (hd₁ : R₁.IsCellDecomposition D₁) (hd₁' : R₁'.IsCellDecomposition D₁')
    (hd₂ : R₂.IsCellDecomposition D₂) (hd₂' : R₂'.IsCellDecomposition D₂')
    {x y : Plane} (hx : x ∈ D₁') (hy : y ∈ D₂')
    (hxy : R₁'.carrier x = R₂'.carrier y) : R₁.carrier x = R₂.carrier y := by
  rw [← h₁.parent_carrier hd₁ hd₁' hx, ← h₂.parent_carrier hd₂ hd₂' hy, hxy]
theorem target_star_subset [Nonempty γ] (h₁ : R₁'.Refines R₁ par) (h₂ : R₂'.Refines R₂ par)
    (hS' : S'.CombInvariants) (hd₁ : R₁.IsCellDecomposition D₁)
    (hd₁' : R₁'.IsCellDecomposition D₁') {x : Plane} (hx : x ∈ D₁') :
    R₂'.star (R₁'.carrier x) ⊆ R₂.star (R₁.carrier x) := by
  rw [← h₁.parent_carrier hd₁ hd₁' hx]
  exact h₂.star_subset hS'
end Refines
theorem star_inter_nonempty_of_star_inter_nonempty {R₁ R₂ : S.Realization} {D₁ D₂ : Set Plane}
    (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂) (hS : S.CombInvariants)
    {σ τ : γ} (hne : (R₁.star σ ∩ R₁.star τ).Nonempty) : (R₂.star σ ∩ R₂.star τ).Nonempty := by
  obtain ⟨p, hpσ, hpτ⟩ := hne
  obtain ⟨α, hσα, hpα⟩ := mem_star_iff.1 hpσ
  obtain ⟨β, hτβ, hpβ⟩ := mem_star_iff.1 hpτ
  have hα : α ∈ S.cells := hS.sub_mem_right hσα
  have hβ : β ∈ S.cells := hS.sub_mem_right hτβ
  rw [h₁.closure_eq hα] at hpα
  obtain ⟨ρ, ⟨hρ, hρα⟩, hpρ⟩ := Set.mem_iUnion₂.1 hpα
  have hρβ : S.sub ρ β := h₁.sub_of_mem hρ hβ hpρ hpβ
  obtain ⟨w, hw⟩ := h₂.nonempty hρ
  exact ⟨w, closure_cell_subset_star hσα (h₂.subset_closure hρ hα hρα hw),
    closure_cell_subset_star hτβ (h₂.subset_closure hρ hβ hρβ hw)⟩
theorem star_inter_nonempty_congr {R₁ R₂ : S.Realization} {D₁ D₂ : Set Plane}
    (h₁ : R₁.IsCellDecomposition D₁) (h₂ : R₂.IsCellDecomposition D₂) (hS : S.CombInvariants)
    {σ τ : γ} : (R₁.star σ ∩ R₁.star τ).Nonempty ↔ (R₂.star σ ∩ R₂.star τ).Nonempty :=
  ⟨star_inter_nonempty_of_star_inter_nonempty h₁ h₂ hS,
    star_inter_nonempty_of_star_inter_nonempty h₂ h₁ hS⟩
namespace IsCellDecomposition
variable {R : S.Realization} {D : Set Plane} {σ : γ} {x y : Plane} {η : ℝ}
theorem star_eq_faces (h : R.IsCellDecomposition D) (hS : S.CombInvariants) (hσ : σ ∈ S.cells) :
    R.star σ = ⋃ F ∈ {F | F ∈ S.faces ∧ S.sub σ F}, closure (R.cell F) := by
  refine Set.Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨τ, hτ, hyτ⟩ := mem_star_iff.1 hy
    have hτc : τ ∈ S.cells := hS.sub_mem_right hτ
    obtain ⟨F, hF, hτF⟩ := hS.mem_face hτc
    have hFc : F ∈ S.cells := S.mem_cells_of_mem_faces hF
    refine Set.mem_iUnion₂.2 ⟨F, ⟨hF, h.sub_trans hσ hτc hFc hτ hτF⟩, ?_⟩
    exact closure_minimal (h.subset_closure hτc hFc hτF) isClosed_closure hyτ
  · exact Set.iUnion₂_subset fun _ hF => closure_cell_subset_star hF.2
theorem mem_closure_face (h : R.IsCellDecomposition D) {F : γ} (hσ : σ ∈ S.cells)
    (hF : F ∈ S.faces) (hsub : S.sub σ F) (hx : x ∈ R.cell σ) : x ∈ closure (R.cell F) :=
  h.subset_closure hσ (S.mem_cells_of_mem_faces hF) hsub hx
theorem dist_le_of_mem_star (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hD : IsBounded D) (hσ : σ ∈ S.cells)
    (hdiam : ∀ ⦃F⦄, F ∈ S.faces → S.sub σ F → diam (closure (R.cell F)) ≤ η)
    (hx : x ∈ R.cell σ) (hy : y ∈ R.star σ) : dist x y ≤ η := by
  rw [h.star_eq_faces hS hσ] at hy
  obtain ⟨F, ⟨hF, hsub⟩, hyF⟩ := Set.mem_iUnion₂.1 hy
  have hbdd : IsBounded (closure (R.cell F)) :=
    (hD.subset (h.cell_subset_domain (S.mem_cells_of_mem_faces hF))).closure
  exact le_trans (dist_le_diam_of_mem hbdd (h.mem_closure_face hσ hF hsub hx) hyF) (hdiam hF hsub)
theorem diam_star_le (h : R.IsCellDecomposition D) (hS : S.CombInvariants) (hD : IsBounded D)
    (hσ : σ ∈ S.cells)
    (hdiam : ∀ ⦃F⦄, F ∈ S.faces → S.sub σ F → diam (closure (R.cell F)) ≤ η) :
    diam (R.star σ) ≤ 2 * η := by
  obtain ⟨x, hx⟩ := h.nonempty hσ
  obtain ⟨F, hF, hσF⟩ := hS.mem_face hσ
  have hη : 0 ≤ η := le_trans diam_nonneg (hdiam hF hσF)
  refine diam_le_of_forall_dist_le (by linarith) fun y hy z hz => ?_
  have hxy : dist x y ≤ η := h.dist_le_of_mem_star hS hD hσ hdiam hx hy
  have hxz : dist x z ≤ η := h.dist_le_of_mem_star hS hD hσ hdiam hx hz
  calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
    _ = dist x y + dist x z := by rw [dist_comm y x]
    _ ≤ 2 * η := by linarith
theorem diam_star_lt (h : R.IsCellDecomposition D) (hS : S.CombInvariants) (hD : IsBounded D)
    (hσ : σ ∈ S.cells)
    (hdiam : ∀ ⦃F⦄, F ∈ S.faces → S.sub σ F → diam (closure (R.cell F)) < η) :
    diam (R.star σ) < 2 * η := by
  classical
  have hfin : {F | F ∈ S.faces ∧ S.sub σ F}.Finite := S.finite_faces.subset fun _ hF => hF.1
  have hne : {F | F ∈ S.faces ∧ S.sub σ F}.Nonempty := by
    obtain ⟨F, hF, hσF⟩ := hS.mem_face hσ
    exact ⟨F, hF, hσF⟩
  obtain ⟨F₀, hF₀, hmax⟩ := Finset.exists_max_image hfin.toFinset
    (fun F => diam (closure (R.cell F))) (hfin.toFinset_nonempty.2 hne)
  rw [Set.Finite.mem_toFinset] at hF₀
  have hle : diam (R.star σ) ≤ 2 * diam (closure (R.cell F₀)) :=
    h.diam_star_le hS hD hσ fun F hF hsub =>
      hmax F (Set.Finite.mem_toFinset hfin |>.2 ⟨hF, hsub⟩)
  exact lt_of_le_of_lt hle (by have := hdiam hF₀.1 hF₀.2; linarith)
theorem diam_star_carrier_lt [Nonempty γ] (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hD : IsBounded D) (hx : x ∈ D)
    (hdiam : ∀ ⦃F⦄, F ∈ S.faces → S.sub (R.carrier x) F → diam (closure (R.cell F)) < η) :
    diam (R.star (R.carrier x)) < 2 * η :=
  h.diam_star_lt hS hD (h.mem_cells_carrier hx) hdiam
end IsCellDecomposition
namespace Refines
variable {S' : CellStructure γ} {R : S.Realization} {R' : S'.Realization} {par : γ → γ}
  {D : Set Plane} {η : ℝ}
theorem diam_cell_le (href : R'.Refines R par) (h : R.IsCellDecomposition D) (hD : IsBounded D)
    {F : γ} (hF : F ∈ S'.cells) :
    diam (closure (R'.cell F)) ≤ diam (closure (R.cell (par F))) :=
  diam_mono (href.closure_cell_subset hF)
    ((hD.subset (h.cell_subset_domain (href.parent_mem_cells hF))).closure)
theorem diam_cell_le_of_forall (href : R'.Refines R par) (h : R.IsCellDecomposition D)
    (hD : IsBounded D) (hdiam : ∀ ⦃F⦄, F ∈ S.faces → diam (closure (R.cell F)) ≤ η)
    {F : γ} (hF : F ∈ S'.faces) : diam (closure (R'.cell F)) ≤ η :=
  le_trans (href.diam_cell_le h hD (S'.mem_cells_of_mem_faces hF))
    (hdiam (href.parent_mem_faces hF))
end Refines
public def cellNbhd (R : S.Realization) (x : Plane) : Set Plane :=
  (⋃ τ ∈ {τ | τ ∈ S.cells ∧ x ∉ closure (R.cell τ)}, closure (R.cell τ))ᶜ
theorem isOpen_cellNbhd (R : S.Realization) (x : Plane) : IsOpen (R.cellNbhd x) :=
  ((S.finite_cells.subset fun _ hτ => hτ.1).isClosed_biUnion
    fun _ _ => isClosed_closure).isOpen_compl
theorem mem_cellNbhd_self (R : S.Realization) (x : Plane) : x ∈ R.cellNbhd x := by
  intro hx
  obtain ⟨τ, hτ, hxτ⟩ := Set.mem_iUnion₂.1 hx
  exact hτ.2 hxτ
theorem cellNbhd_mem_nhds (R : S.Realization) (x : Plane) : R.cellNbhd x ∈ nhds x :=
  (isOpen_cellNbhd R x).mem_nhds (mem_cellNbhd_self R x)
theorem mem_closure_of_mem_cellNbhd {R : S.Realization} {x z : Plane} {τ : γ} (hτ : τ ∈ S.cells)
    (hz : z ∈ R.cellNbhd x) (hzτ : z ∈ closure (R.cell τ)) : x ∈ closure (R.cell τ) := by
  by_contra hx
  exact hz (Set.mem_iUnion₂.2 ⟨τ, ⟨hτ, hx⟩, hzτ⟩)
namespace IsCellDecomposition
variable {R : S.Realization} {D : Set Plane} {x z : Plane}
theorem sub_carrier_of_mem_cellNbhd [Nonempty γ] (h : R.IsCellDecomposition D) (hx : x ∈ D)
    (hz : z ∈ R.cellNbhd x) (hzD : z ∈ D) : S.sub (R.carrier x) (R.carrier z) := by
  have hxclos : x ∈ closure (R.cell (R.carrier z)) :=
    mem_closure_of_mem_cellNbhd (h.mem_cells_carrier hzD) hz
      (_root_.subset_closure (h.mem_cell_carrier hzD))
  exact h.sub_of_mem (h.mem_cells_carrier hx) (h.mem_cells_carrier hzD)
    (h.mem_cell_carrier hx) hxclos
theorem cell_neighborhood [Nonempty γ] (h : R.IsCellDecomposition D) (hS : S.CombInvariants)
    (hx : x ∈ D) (hz : z ∈ R.cellNbhd x) (hzD : z ∈ D) :
    S.sub (R.carrier x) (R.carrier z) ∧ R.star (R.carrier z) ⊆ R.star (R.carrier x) := by
  have hsub := h.sub_carrier_of_mem_cellNbhd hx hz hzD
  exact ⟨hsub, h.star_anti_of_sub hS (h.mem_cells_carrier hx) (h.mem_cells_carrier hzD) hsub⟩
end IsCellDecomposition
theorem pos_pair_subset_edgeArc (R : S.Realization) {e a b : γ} (hl : S.skel.IsLink e a b) :
    ({R.pos a, R.pos b} : Set Plane) ⊆ Graph.edgeArc R.drawing e := by
  obtain ⟨-, -, hlink⟩ := R.isDrawing.edge_param (by rw [Graph.edgeSet_map]; exact hl.edge_mem)
  have h0 : R.drawing e 0 ∈ Graph.edgeArc R.drawing e := Set.mem_image_of_mem _ zero_mem_I
  have h1 : R.drawing e 1 ∈ Graph.edgeArc R.drawing e := Set.mem_image_of_mem _ one_mem_I
  have hpair : ({R.pos a, R.pos b} : Set Plane) = {R.drawing e 0, R.drawing e 1} := by
    rcases (hl.map R.pos).eq_and_eq_or_eq_and_eq hlink with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb]; exact Set.pair_comm _ _
  rw [hpair]
  rintro z (rfl | rfl)
  exacts [h0, h1]
end Realization
namespace SkeletonHomeo
variable {R₁ R₂ : S.Realization} {D₁ D₂ : Set Plane} {σ : γ} {x : Plane}
theorem image_cell (g : SkeletonHomeo R₁ R₂) (hσ : σ ∈ V(S.skel) ∪ E(S.skel)) :
    g.toFun '' R₁.cell σ = R₂.cell σ := by
  rcases hσ with hv | he
  · rw [R₁.cell_vertex hv, R₂.cell_vertex hv, Set.image_singleton, g.pos_apply hv]
  · obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    have harc : Graph.edgeArc R₁.drawing σ ⊆ R₁.skeletonSet :=
      Graph.edgeArc_subset_pointSet (by rw [Realization.edgeSet_graph]; exact he)
    rw [R₁.cell_edge hl, R₂.cell_edge hl,
      (g.injOn.mono harc).image_sdiff_subset (R₁.pos_pair_subset_edgeArc hl),
      g.edgeArc_image he, Set.image_pair, g.pos_apply hl.left_mem, g.pos_apply hl.right_mem]
theorem carrier_congr [Nonempty γ] (g : SkeletonHomeo R₁ R₂) (h₁ : R₁.IsCellDecomposition D₁)
    (h₂ : R₂.IsCellDecomposition D₂) (hσ : σ ∈ V(S.skel) ∪ E(S.skel)) (hx : x ∈ R₁.cell σ) :
    R₂.carrier (g.toFun x) = R₁.carrier x := by
  have hcells : σ ∈ S.cells := by
    rcases hσ with hv | he
    exacts [S.mem_cells_of_mem_vertexSet hv, S.mem_cells_of_mem_edgeSet he]
  have hgx : g.toFun x ∈ R₂.cell σ := by
    rw [← g.image_cell hσ]; exact Set.mem_image_of_mem _ hx
  rw [h₁.carrier_eq hcells hx, h₂.carrier_eq hcells hgx]
end SkeletonHomeo
variable {S' : CellStructure γ} {R : S.Realization} {R' : S'.Realization} {par : γ → γ}
  {c : γ} {N : Set γ} {D : Set Plane}
theorem refines_of_elementary (hc : c ∈ S.cells) (hcells : S'.cells = (S.cells \ {c}) ∪ N)
    (hfresh : ∀ ⦃σ⦄, σ ∈ N → σ ∉ S.cells) (hpar_new : ∀ ⦃σ⦄, σ ∈ N → par σ = c)
    (hpar_old : ∀ ⦃σ⦄, σ ∈ S.cells → par σ = σ)
    (hfaces : ∀ ⦃F⦄, F ∈ S'.faces → par F ∈ S.faces)
    (hsub : ∀ ⦃σ τ⦄, S'.sub σ τ → S.sub (par σ) (par τ))
    (hcell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ c → R'.cell σ = R.cell σ)
    (h : R.IsCellDecomposition D) (h' : R'.IsCellDecomposition D) : R'.Refines R par where
  parent_mem_cells := by
    intro σ hσ
    rw [hcells] at hσ
    rcases hσ with ⟨hσc, -⟩ | hσN
    · rw [hpar_old hσc]; exact hσc
    · rw [hpar_new hσN]; exact hc
  parent_mem_faces := hfaces
  sub_parent := hsub
  cell_subset := by
    intro σ hσ
    have hσ' := hσ
    rw [hcells] at hσ'
    rcases hσ' with ⟨hσc, hσne⟩ | hσN
    · rw [hpar_old hσc, hcell_eq hσc hσne]
    · rw [hpar_new hσN]
      intro w hw
      obtain ⟨ρ, hρ, hwρ⟩ := h.exists_cell (h'.cell_subset_domain hσ hw)
      by_cases hρc : ρ = c
      · exact hρc ▸ hwρ
      · have hρ' : ρ ∈ S'.cells := by rw [hcells]; exact Or.inl ⟨hρ, hρc⟩
        have hne : σ ≠ ρ := by rintro rfl; exact hfresh hσN hρ
        have hwρ' : w ∈ R'.cell ρ := by rw [hcell_eq hρ hρc]; exact hwρ
        exact absurd hwρ' (Set.disjoint_left.1 (h'.disjoint hσ hρ' hne) hw)
namespace SubdivData
variable {d : S.SubdivData}
theorem IsRefinement.refines (hS : S.CombInvariants) {R : S.Realization}
    {R' : (S.subdivideEdge d).Realization} (href : d.IsRefinement R R') :
    R'.Refines R d.parent where
  parent_mem_cells := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσc, -⟩ | hσN
    · rw [d.parent_of_mem_cells hσc]; exact hσc
    · rw [d.parent_of_mem_newCells hσN]; exact d.edge_mem_cells
  parent_mem_faces := by
    intro F hF
    rw [subdivideEdge_faces] at hF
    rw [d.parent_of_mem_cells (S.mem_cells_of_mem_faces hF)]
    exact hF
  sub_parent := fun _ _ h => d.sub_parent hS h
  cell_subset := by
    intro σ hσ
    rw [subdivideEdge_cells] at hσ
    rcases hσ with ⟨hσc, hσe⟩ | hσN
    · rw [d.parent_of_mem_cells hσc, href.cell_eq hσc hσe]
    · rw [d.parent_of_mem_newCells hσN]; exact href.cell_subset_edge hσN
end SubdivData
namespace SplitData
variable {d : S.SplitData}
theorem refines (hS : S.CombInvariants) {R : S.Realization}
    {R' : (S.splitFace d).Realization} {D : Set Plane} (h : R.IsCellDecomposition D)
    (h' : R'.IsCellDecomposition D)
    (hcell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ d.face → R'.cell σ = R.cell σ) :
    R'.Refines R d.parent := by
  refine refines_of_elementary d.face_mem_cells (splitFace_cells d)
    (fun _ hσ => notMem_cells_of_mem_newCells hσ) (fun _ hσ => d.parent_of_mem_newCells hσ)
    (fun _ hσ => d.parent_of_mem_cells hσ) ?_ (fun _ _ h => d.sub_parent hS h) hcell_eq h h'
  intro F hF
  rw [splitFace_faces] at hF
  rcases hF with rfl | rfl | ⟨hFc, -⟩
  · rw [d.parent_of_mem_newCells d.face₁_mem_newCells]; exact d.face_mem
  · rw [d.parent_of_mem_newCells d.face₂_mem_newCells]; exact d.face_mem
  · rw [d.parent_of_mem_cells (S.mem_cells_of_mem_faces hFc)]; exact hFc
end SplitData
example {γ : Type*} [Nonempty γ] (St : ℕ → CellStructure γ)
    (R : ∀ n, (St n).Realization) (R' : ∀ n, (St n).Realization)
    (par : ℕ → γ → γ) (D D' : Set Plane) (hD' : IsBounded D')
    (hd : ∀ n, (R n).IsCellDecomposition D) (hd' : ∀ n, (R' n).IsCellDecomposition D')
    (hcomb : ∀ n, (St n).CombInvariants)
    (href : ∀ n, (R (n + 1)).Refines (R n) (par n))
    (href' : ∀ n, (R' (n + 1)).Refines (R' n) (par n))
    (η : ℕ → ℝ) (x : Plane) (hx : x ∈ D)
    (hmesh : ∀ n, ∀ ⦃F : γ⦄, F ∈ (St n).faces → (St n).sub ((R n).carrier x) F →
      diam (closure ((R' n).cell F)) < η n) :
    (∀ n, (R' (n + 1)).star ((R (n + 1)).carrier x) ⊆ (R' n).star ((R n).carrier x)) ∧
      (∀ n, ((R' n).star ((R n).carrier x)).Nonempty) ∧
      (∀ n, IsCompact ((R' n).star ((R n).carrier x))) ∧
      (∀ n, diam ((R' n).star ((R n).carrier x)) < 2 * η n) :=
  ⟨fun n => (href n).target_star_subset (href' n) (hcomb (n + 1)) (hd n) (hd (n + 1)) hx,
    fun n => (hd' n).star_nonempty ((hd n).mem_cells_carrier hx),
    fun n => (hd' n).isCompact_star (hcomb n) hD',
    fun n => (hd' n).diam_star_lt (hcomb n) hD' ((hd n).mem_cells_carrier hx) (hmesh n)⟩
end CellStructure
end Schoenflies
end


-- === MOD: Schoenflies.CellulationInvariants ===
section
open Set Bornology
open scoped Graph
namespace Schoenflies
namespace CellStructure
variable {γ : Type*} {S : CellStructure γ}
public def subcells (S : CellStructure γ) (τ : γ) : Set γ := {σ | σ ∈ S.cells ∧ S.sub σ τ}
theorem mem_subcells_iff {σ τ : γ} : σ ∈ S.subcells τ ↔ σ ∈ S.cells ∧ S.sub σ τ := Iff.rfl
theorem subcells_subset_cells {τ : γ} : S.subcells τ ⊆ S.cells := fun _ h => h.1
namespace Realization
variable {R : S.Realization} {D : Set Plane} {F T σ τ : γ}
public def cellUnion (R : S.Realization) (Cs : Set γ) : Set Plane := ⋃ σ ∈ Cs, R.cell σ
theorem mem_cellUnion_iff {Cs : Set γ} {z : Plane} :
    z ∈ R.cellUnion Cs ↔ ∃ σ ∈ Cs, z ∈ R.cell σ := by
  simp only [cellUnion, Set.mem_iUnion, exists_prop]
theorem cellUnion_mono {Cs Ds : Set γ} (h : Cs ⊆ Ds) : R.cellUnion Cs ⊆ R.cellUnion Ds :=
  Set.biUnion_subset_biUnion_left h
theorem cell_subset_cellUnion {Cs : Set γ} (h : σ ∈ Cs) : R.cell σ ⊆ R.cellUnion Cs :=
  Set.subset_biUnion_of_mem (u := fun ρ => R.cell ρ) h
theorem cellUnion_union (R : S.Realization) (Cs Ds : Set γ) :
    R.cellUnion (Cs ∪ Ds) = R.cellUnion Cs ∪ R.cellUnion Ds := Set.biUnion_union _ _ _
theorem cellUnion_insert (R : S.Realization) (σ : γ) (Cs : Set γ) :
    R.cellUnion (insert σ Cs) = R.cell σ ∪ R.cellUnion Cs := Set.biUnion_insert _ _ _
@[simp] theorem cellUnion_empty (R : S.Realization) : R.cellUnion ∅ = ∅ := Set.biUnion_empty _
@[simp] theorem cellUnion_singleton (R : S.Realization) (σ : γ) :
    R.cellUnion {σ} = R.cell σ := Set.biUnion_singleton _ _
theorem cellUnion_pair (R : S.Realization) (σ τ : γ) :
    R.cellUnion {σ, τ} = R.cell σ ∪ R.cell τ := Set.biUnion_pair _ _ _
theorem cellUnion_subset {Cs : Set γ} {A : Set Plane} (h : ∀ σ ∈ Cs, R.cell σ ⊆ A) :
    R.cellUnion Cs ⊆ A := Set.iUnion₂_subset h
theorem cellUnion_congr {S₁ S₂ : CellStructure γ} {R₁ : S₁.Realization} {R₂ : S₂.Realization}
    {Cs : Set γ} (h : ∀ σ ∈ Cs, R₁.cell σ = R₂.cell σ) : R₁.cellUnion Cs = R₂.cellUnion Cs :=
  Set.iUnion₂_congr h
public def faceBoundary (R : S.Realization) (F : γ) : Set Plane := R.cellUnion (S.subcells F \ {F})
namespace IsCellDecomposition
theorem closure_cell_eq (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    closure (R.cell τ) = R.cellUnion (S.subcells τ) := h.closure_eq hτ
theorem mem_subcells_self (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) : τ ∈ S.subcells τ :=
  ⟨hτ, h.sub_refl hτ⟩
theorem closure_cell_eq_union (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    closure (R.cell τ) = R.cell τ ∪ R.faceBoundary τ := by
  rw [h.closure_cell_eq hτ, faceBoundary, ← R.cellUnion_insert,
    Set.insert_sdiff_singleton, Set.insert_eq_self.2 (h.mem_subcells_self hτ)]
theorem disjoint_faceBoundary (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells) :
    Disjoint (R.cell τ) (R.faceBoundary τ) := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨σ, ⟨⟨hσ, -⟩, hσne⟩, hzσ⟩ := mem_cellUnion_iff.1 hz'
  exact Set.disjoint_left.1 (h.disjoint hτ hσ (Ne.symm hσne)) hz hzσ
theorem faceBoundary_eq_frontier (h : R.IsCellDecomposition D) (hτ : τ ∈ S.cells)
    (hopen : IsOpen (R.cell τ)) : R.faceBoundary τ = frontier (R.cell τ) := by
  rw [hopen.frontier_eq, h.closure_cell_eq_union hτ, Set.union_sdiff_left,
    sdiff_eq_left.2 (h.disjoint_faceBoundary hτ).symm]
end IsCellDecomposition
public structure IsFaceJordan (R : S.Realization) : Prop where
  isJordanCurve : ∀ ⦃F⦄, F ∈ S.faces → IsJordanCurve (frontier (R.cell F))
  cell_eq_inside : ∀ ⦃F⦄, F ∈ S.faces → R.cell F = inside (frontier (R.cell F))
namespace IsFaceJordan
theorem isSeparating (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) :
    IsSeparating (frontier (R.cell F)) :=
  jordan_curve_theorem (hJ.isJordanCurve hF)
theorem isOpen (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : IsOpen (R.cell F) := by
  rw [hJ.cell_eq_inside hF]
  exact (hJ.isSeparating hF).isOpen_inside
theorem isConnected (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : IsConnected (R.cell F) := by
  rw [hJ.cell_eq_inside hF]
  exact (hJ.isSeparating hF).isConnected_inside
theorem isBounded (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : IsBounded (R.cell F) := by
  rw [hJ.cell_eq_inside hF]
  exact (hJ.isSeparating hF).isBounded_inside
theorem nonempty (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) : (R.cell F).Nonempty :=
  (hJ.isConnected hF).nonempty
theorem isCompact_closure (hJ : R.IsFaceJordan) (hF : F ∈ S.faces) :
    IsCompact (closure (R.cell F)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure (hJ.isBounded hF).closure
theorem faceBoundary_eq (hJ : R.IsFaceJordan) (h : R.IsCellDecomposition D) (hF : F ∈ S.faces) :
    R.faceBoundary F = frontier (R.cell F) :=
  h.faceBoundary_eq_frontier (S.mem_cells_of_mem_faces hF) (hJ.isOpen hF)
theorem isJordanCurve_faceBoundary (hJ : R.IsFaceJordan) (h : R.IsCellDecomposition D)
    (hF : F ∈ S.faces) : IsJordanCurve (R.faceBoundary F) := by
  rw [hJ.faceBoundary_eq h hF]; exact hJ.isJordanCurve hF
theorem cell_eq_inside_faceBoundary (hJ : R.IsFaceJordan) (h : R.IsCellDecomposition D)
    (hF : F ∈ S.faces) : R.cell F = inside (R.faceBoundary F) := by
  rw [hJ.faceBoundary_eq h hF]; exact hJ.cell_eq_inside hF
end IsFaceJordan
namespace IsCellDecomposition
theorem face_eq_of_isFaceJordan (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan)
    (hF : F ∈ S.faces) (hT : T ∈ S.faces) (hsub : R.cell F ⊆ closure (R.cell T)) : F = T :=
  h.face_eq hF hT (hJ.isOpen hF) hsub
theorem sub_face_eq (h : R.IsCellDecomposition D) (hJ : R.IsFaceJordan)
    (hF : F ∈ S.faces) (hT : T ∈ S.faces) (hsub : S.sub F T) : F = T :=
  h.face_eq_of_isFaceJordan hJ hF hT
    (h.subset_closure (S.mem_cells_of_mem_faces hF) (S.mem_cells_of_mem_faces hT) hsub)
end IsCellDecomposition
end Realization
namespace SubdivData
variable {d : S.SubdivData} {R : S.Realization} {R' : (S.subdivideEdge d).Realization} {F : γ}
theorem IsRefinement.cell_face_eq (href : d.IsRefinement R R') (hF : F ∈ S.faces) :
    R'.cell F = R.cell F :=
  href.cell_eq (S.mem_cells_of_mem_faces hF) (S.faces_ne_edgeSet hF d.edge_mem_edgeSet)
theorem IsRefinement.isFaceJordan (href : d.IsRefinement R R') (hJ : R.IsFaceJordan) :
    R'.IsFaceJordan where
  isJordanCurve := by
    intro F hF
    rw [subdivideEdge_faces] at hF
    rw [href.cell_face_eq hF]
    exact hJ.isJordanCurve hF
  cell_eq_inside := by
    intro F hF
    rw [subdivideEdge_faces] at hF
    rw [href.cell_face_eq hF]
    exact hJ.cell_eq_inside hF
theorem IsRefinement.isCellDecomposition_and_isFaceJordan (hS : S.CombInvariants)
    (href : d.IsRefinement R R') {D : Set Plane} (h : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    R'.IsCellDecomposition D ∧ R'.IsFaceJordan ∧ R'.Refines R d.parent :=
  ⟨href.isCellDecomposition hS h, href.isFaceJordan hJ, href.refines hS⟩
theorem exists_substWalk (d : S.SubdivData) {u v : γ} {W : List γ} (h : S.skel.IsWalk u W v) :
    ∃ W', d.SubstWalk u W W' := by
  induction h with
  | nil hx => exact ⟨[], .nil _⟩
  | @cons a w b f W hl _ ih =>
    obtain ⟨W', hW'⟩ := ih
    by_cases hf : f = d.edge
    · subst hf
      rcases d.isLink.eq_and_eq_or_eq_and_eq hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · subst h₁; subst h₂; exact ⟨_, .forward hW'⟩
      · subst h₁; subst h₂; exact ⟨_, .backward hW'⟩
    · exact ⟨_, .other hl hf hW'⟩
theorem newVertex_mem_skeleton_vertexSet (d : S.SubdivData) :
    d.newVertex ∈ V(d.skeleton) := by
  rw [d.skeleton_vertexSet]; exact Set.mem_insert _ _
theorem SubstWalk.isWalk {d : S.SubdivData} {u v : γ} {W W' : List γ}
    (hsub : d.SubstWalk u W W') (h : S.skel.IsWalk u W v) : d.skeleton.IsWalk u W' v := by
  induction hsub generalizing v with
  | nil u =>
    cases h with
    | nil hx =>
      exact .nil (by rw [d.skeleton_vertexSet]; exact Set.mem_insert_of_mem _ hx)
  | forward hs ih =>
    cases h with
    | cons hl hW =>
      have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.left d.newVertex :=
        d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.newVertex d.right :=
        d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact .cons hlink₁ (.cons hlink₂ (ih (d.isLink.right_unique hl ▸ hW)))
  | backward hs ih =>
    cases h with
    | cons hl hW =>
      have hlink₂ : d.skeleton.IsLink d.newEdge₂ d.right d.newVertex :=
        d.skeleton_isLink.2 (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩))
      have hlink₁ : d.skeleton.IsLink d.newEdge₁ d.newVertex d.left :=
        d.skeleton_isLink.2 (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))
      exact .cons hlink₂ (.cons hlink₁ (ih (d.isLink.symm.right_unique hl ▸ hW)))
  | other hl hf hs ih =>
    cases h with
    | cons hl' hW =>
      have hlink : d.skeleton.IsLink _ _ _ :=
        d.skeleton_isLink.2 (Or.inl ⟨hl, hf,
          fun hh => d.newEdge₁_notMem_edgeSet (hh ▸ hl.edge_mem),
          fun hh => d.newEdge₂_notMem_edgeSet (hh ▸ hl.edge_mem)⟩)
      exact .cons hlink (ih (hl.right_unique hl' ▸ hW))
theorem SubstWalk.eq_of_notMem {d : S.SubdivData} {u : γ} {W W' : List γ}
    (hsub : d.SubstWalk u W W') (h : d.edge ∉ W) : W' = W := by
  induction hsub with
  | nil u => rfl
  | forward hs ih => exact absurd (List.mem_cons_self ..) h
  | backward hs ih => exact absurd (List.mem_cons_self ..) h
  | other hl hf hs ih => rw [ih fun hh => h (List.mem_cons_of_mem _ hh)]
theorem boundary_isWalk (d : S.SubdivData) {F : γ} (hF : F ∈ S.faces) :
    ∃ u, d.skeleton.IsWalk u ((S.subdivideEdge d).boundary F) u := by
  obtain ⟨u, hW, hsub⟩ := d.boundary_subst hF
  exact ⟨u, SubdivData.SubstWalk.isWalk hsub hW⟩
end SubdivData
namespace SplitData
variable {d : S.SplitData} {R : S.Realization} {R' : (S.splitFace d).Realization}
public def earNewCells (d : S.SplitData) : Set γ := (V(d.ear) \ {d.source, d.target}) ∪ E(d.ear)
theorem newCells_eq (d : S.SplitData) : d.newCells = d.earNewCells ∪ {d.face₁, d.face₂} := rfl
theorem earNewCells_subset_newCells (d : S.SplitData) : d.earNewCells ⊆ d.newCells :=
  Set.subset_union_left
theorem earNewCells_subset_earCells (d : S.SplitData) : d.earNewCells ⊆ d.earCells := by
  rintro z (⟨hz, -⟩ | hz)
  exacts [Or.inl hz, Or.inr hz]
theorem mem_earNewCells_of_mem_ear_vertexSet {z : γ} (hz : z ∈ V(d.ear)) (hs : z ≠ d.source)
    (ht : z ≠ d.target) : z ∈ d.earNewCells :=
  Or.inl ⟨hz, by rintro (h | h); exacts [hs h, ht h]⟩
theorem mem_earNewCells_of_mem_ear_edgeSet {f : γ} (hf : f ∈ E(d.ear)) : f ∈ d.earNewCells :=
  Or.inr hf
theorem mem_splitFace_cells_of_earNew {z : γ} (hz : z ∈ d.earNewCells) :
    z ∈ (S.splitFace d).cells :=
  d.mem_splitFace_cells_of_new (d.earNewCells_subset_newCells hz)
theorem subRel_iff_of_mem_cells (hS : S.CombInvariants) (d : S.SplitData) {σ τ : γ}
    (hτc : τ ∈ S.cells) (hτf : τ ≠ d.face) :
    d.subRel σ τ ↔ (σ ∈ S.cells ∧ σ ≠ d.face ∧ S.sub σ τ) := by
  refine ⟨fun h => ?_, fun h => d.subRel_of_old h.1 hτc h.2.1 hτf h.2.2⟩
  rcases h with ⟨-, -, hσf, -, hsub⟩ | ⟨heq, hσn⟩ | hinc | ⟨heq, -⟩ | ⟨heq, -⟩
  · exact ⟨hS.sub_mem_left hsub, hσf, hsub⟩
  · exact absurd (heq ▸ hσn) (notMem_newCells_of_mem_cells hτc)
  · exact absurd hτc (d.edge_fresh hinc.edge_mem)
  · exact absurd (heq ▸ hτc) d.face₁_notMem
  · exact absurd (heq ▸ hτc) d.face₂_notMem
theorem subcells_of_mem_cells (hS : S.CombInvariants) (d : S.SplitData) {τ : γ}
    (hτc : τ ∈ S.cells) (hτf : τ ≠ d.face) : (S.splitFace d).subcells τ = S.subcells τ := by
  ext σ
  constructor
  · rintro ⟨-, hsub⟩
    obtain ⟨hσc, -, hσ⟩ := (subRel_iff_of_mem_cells hS d hτc hτf).1 hsub
    exact ⟨hσc, hσ⟩
  · rintro ⟨hσc, hσ⟩
    have hσf : σ ≠ d.face := by
      rintro rfl
      exact hτf (hS.face_maximal d.face_mem hσ)
    exact ⟨d.mem_splitFace_cells_of_old hσc hσf,
      (subRel_iff_of_mem_cells hS d hτc hτf).2 ⟨hσc, hσf, hσ⟩⟩
theorem subRel_earVertex_iff (d : S.SplitData) {z σ : γ} (hz : z ∈ V(d.ear)) (hs : z ≠ d.source)
    (ht : z ≠ d.target) : d.subRel σ z ↔ σ = z := by
  have hzn : z ∈ d.newCells :=
    d.earNewCells_subset_newCells (mem_earNewCells_of_mem_ear_vertexSet hz hs ht)
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨h, h ▸ hzn⟩)⟩
  rcases h with ⟨-, hzn', -, -, -⟩ | ⟨heq, -⟩ | hinc | ⟨heq, -⟩ | ⟨heq, -⟩
  · exact absurd hzn hzn'
  · exact heq
  · exact absurd hinc.edge_mem (Set.disjoint_left.1 d.ear_disjoint hz)
  · exact absurd (heq ▸ hz) fun hh => d.face₁_notMem_ear (Or.inl hh)
  · exact absurd (heq ▸ hz) fun hh => d.face₂_notMem_ear (Or.inl hh)
theorem subRel_earEdge_iff (d : S.SplitData) {f a b σ : γ} (hl : d.ear.IsLink f a b) :
    d.subRel σ f ↔ (σ = f ∨ σ = a ∨ σ = b) := by
  have hfn : f ∈ d.newCells :=
    d.earNewCells_subset_newCells (mem_earNewCells_of_mem_ear_edgeSet hl.edge_mem)
  constructor
  · intro h
    rcases h with ⟨-, hfn', -, -, -⟩ | ⟨heq, -⟩ | hinc | ⟨heq, -⟩ | ⟨heq, -⟩
    · exact absurd hfn hfn'
    · exact Or.inl heq
    · exact Or.inr (hinc.eq_or_eq_of_isLink hl)
    · exact absurd (heq ▸ hl.edge_mem) fun hh => d.face₁_notMem_ear (Or.inr hh)
    · exact absurd (heq ▸ hl.edge_mem) fun hh => d.face₂_notMem_ear (Or.inr hh)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, hfn⟩)
    · exact Or.inr (Or.inr (Or.inl hl.inc_left))
    · exact Or.inr (Or.inr (Or.inl hl.inc_right))
theorem subcells_earVertex (d : S.SplitData) {z : γ} (hz : z ∈ V(d.ear)) (hs : z ≠ d.source)
    (ht : z ≠ d.target) : (S.splitFace d).subcells z = {z} := by
  ext σ
  refine ⟨fun hσ => (d.subRel_earVertex_iff hz hs ht).1 hσ.2, ?_⟩
  rintro rfl
  exact ⟨d.mem_splitFace_cells_of_earNew (mem_earNewCells_of_mem_ear_vertexSet hz hs ht),
    (d.subRel_earVertex_iff hz hs ht).2 rfl⟩
theorem subcells_earEdge (d : S.SplitData) {f a b : γ} (hl : d.ear.IsLink f a b) :
    (S.splitFace d).subcells f = {f, a, b} := by
  ext σ
  refine ⟨fun hσ => (d.subRel_earEdge_iff hl).1 hσ.2,
    fun hσ => ⟨?_, (d.subRel_earEdge_iff hl).2 hσ⟩⟩
  rcases hσ with rfl | rfl | rfl
  · exact d.mem_splitFace_cells_of_earNew (mem_earNewCells_of_mem_ear_edgeSet hl.edge_mem)
  · exact d.mem_splitFace_cells_of_ear (Or.inl hl.left_mem)
  · exact d.mem_splitFace_cells_of_ear (Or.inl hl.right_mem)
theorem subcells_face₁ (d : S.SplitData) :
    (S.splitFace d).subcells d.face₁ = {d.face₁} ∪ d.earCells ∪ d.cells₁ := by
  ext σ
  constructor
  · intro hσ
    rcases d.subRel_face₁_iff.1 hσ.2 with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  · intro hσ
    have hcell : σ ∈ (S.splitFace d).cells := by
      rcases hσ with (rfl | h) | h
      · exact d.mem_splitFace_cells_of_new d.face₁_mem_newCells
      · exact d.mem_splitFace_cells_of_ear h
      · exact d.mem_splitFace_cells_of_old (d.cells₁_subset h) (d.cells₁_ne_face h)
    refine ⟨hcell, d.subRel_face₁_iff.2 ?_⟩
    rcases hσ with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
theorem subcells_face₂ (d : S.SplitData) :
    (S.splitFace d).subcells d.face₂ = {d.face₂} ∪ d.earCells ∪ d.cells₂ := by
  ext σ
  constructor
  · intro hσ
    rcases d.subRel_face₂_iff.1 hσ.2 with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  · intro hσ
    have hcell : σ ∈ (S.splitFace d).cells := by
      rcases hσ with (rfl | h) | h
      · exact d.mem_splitFace_cells_of_new d.face₂_mem_newCells
      · exact d.mem_splitFace_cells_of_ear h
      · exact d.mem_splitFace_cells_of_old (d.cells₂_subset h) (d.cells₂_ne_face h)
    refine ⟨hcell, d.subRel_face₂_iff.2 ?_⟩
    rcases hσ with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
public structure IsRefinement (d : S.SplitData) (R : S.Realization)
    (R' : (S.splitFace d).Realization) : Prop where
  cell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ d.face → R'.cell σ = R.cell σ
  cell_face : R.cell d.face =
    R'.cell d.face₁ ∪ R'.cell d.face₂ ∪ R'.cellUnion d.earNewCells
  nonempty : ∀ ⦃σ⦄, σ ∈ d.newCells → (R'.cell σ).Nonempty
  disjoint : ∀ ⦃σ τ⦄, σ ∈ d.newCells → τ ∈ d.newCells → σ ≠ τ → Disjoint (R'.cell σ) (R'.cell τ)
  closure_earVertex : ∀ ⦃z⦄, z ∈ V(d.ear) → z ≠ d.source → z ≠ d.target →
    closure (R'.cell z) = R'.cell z
  closure_earEdge : ∀ ⦃f a b⦄, d.ear.IsLink f a b →
    closure (R'.cell f) = R'.cell f ∪ (R'.cell a ∪ R'.cell b)
  closure_face₁ : closure (R'.cell d.face₁) =
    R'.cell d.face₁ ∪ R'.cellUnion d.earCells ∪ R'.cellUnion d.cells₁
  closure_face₂ : closure (R'.cell d.face₂) =
    R'.cell d.face₂ ∪ R'.cellUnion d.earCells ∪ R'.cellUnion d.cells₂
namespace IsRefinement
variable {D : Set Plane}
theorem cell_subset_face (href : d.IsRefinement R R') {σ : γ} (hσ : σ ∈ d.newCells) :
    R'.cell σ ⊆ R.cell d.face := by
  rw [href.cell_face]
  rcases hσ with hσ | hσ
  · exact fun _ hz => Or.inr (R'.cell_subset_cellUnion hσ hz)
  · rcases hσ with rfl | rfl
    exacts [fun _ hz => Or.inl (Or.inl hz), fun _ hz => Or.inl (Or.inr hz)]
theorem isCellDecomposition (hS : S.CombInvariants) (href : d.IsRefinement R R')
    (h : R.IsCellDecomposition D) : R'.IsCellDecomposition D where
  nonempty := by
    intro σ hσ
    rw [splitFace_cells] at hσ
    rcases hσ with ⟨hσc, hσf⟩ | hσn
    · rw [href.cell_eq hσc hσf]; exact h.nonempty hσc
    · exact href.nonempty hσn
  disjoint := by
    intro σ τ hσ hτ hne
    rw [splitFace_cells] at hσ hτ
    rcases hσ with ⟨hσc, hσf⟩ | hσn <;> rcases hτ with ⟨hτc, hτf⟩ | hτn
    · rw [href.cell_eq hσc hσf, href.cell_eq hτc hτf]; exact h.disjoint hσc hτc hne
    · rw [href.cell_eq hσc hσf]
      exact (h.disjoint hσc d.face_mem_cells hσf).mono_right (href.cell_subset_face hτn)
    · rw [href.cell_eq hτc hτf]
      exact (h.disjoint d.face_mem_cells hτc (Ne.symm hτf)).mono_left
        (href.cell_subset_face hσn)
    · exact href.disjoint hσn hτn hne
  iUnion_eq := by
    rw [← h.iUnion_eq]
    ext z
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨σ, hσ, hz⟩
      rw [splitFace_cells] at hσ
      rcases hσ with ⟨hσc, hσf⟩ | hσn
      · exact ⟨σ, hσc, by rwa [href.cell_eq hσc hσf] at hz⟩
      · exact ⟨d.face, d.face_mem_cells, href.cell_subset_face hσn hz⟩
    · rintro ⟨σ, hσ, hz⟩
      by_cases hσf : σ = d.face
      · subst hσf
        rw [href.cell_face] at hz
        rcases hz with hz | hz
        · rcases hz with hz | hz
          · exact ⟨d.face₁, d.mem_splitFace_cells_of_new d.face₁_mem_newCells, hz⟩
          · exact ⟨d.face₂, d.mem_splitFace_cells_of_new d.face₂_mem_newCells, hz⟩
        · obtain ⟨ρ, hρ, hzρ⟩ := Realization.mem_cellUnion_iff.1 hz
          exact ⟨ρ, d.mem_splitFace_cells_of_earNew hρ, hzρ⟩
      · exact ⟨σ, d.mem_splitFace_cells_of_old hσ hσf, by rwa [href.cell_eq hσ hσf]⟩
  closure_eq := by
    intro τ hτ
    change closure (R'.cell τ) = R'.cellUnion ((S.splitFace d).subcells τ)
    rw [splitFace_cells] at hτ
    rcases hτ with ⟨hτc, hτf⟩ | hτn
    ·
      rw [href.cell_eq hτc hτf, h.closure_cell_eq hτc, d.subcells_of_mem_cells hS hτc hτf]
      refine Set.iUnion₂_congr fun σ hσ => ?_
      refine (href.cell_eq hσ.1 ?_).symm
      rintro rfl
      exact hτf (hS.face_maximal d.face_mem hσ.2)
    · rcases hτn with hτn | hτn
      · rcases hτn with ⟨hzV, hznot⟩ | hfE
        ·
          have hs : τ ≠ d.source := fun hh => hznot (Or.inl hh)
          have ht : τ ≠ d.target := fun hh => hznot (Or.inr hh)
          rw [d.subcells_earVertex hzV hs ht, Realization.cellUnion_singleton,
            href.closure_earVertex hzV hs ht]
        ·
          obtain ⟨a, b, hl⟩ := Graph.exists_isLink_of_mem_edgeSet hfE
          rw [d.subcells_earEdge hl, href.closure_earEdge hl, Realization.cellUnion_insert,
            Realization.cellUnion_pair]
      · rcases hτn with rfl | rfl
        · rw [href.closure_face₁, d.subcells_face₁, Realization.cellUnion_union,
            Realization.cellUnion_union, Realization.cellUnion_singleton]
        · rw [href.closure_face₂, d.subcells_face₂, Realization.cellUnion_union,
            Realization.cellUnion_union, Realization.cellUnion_singleton]
theorem refines (hS : S.CombInvariants) (href : d.IsRefinement R R')
    (h : R.IsCellDecomposition D) : R'.Refines R d.parent :=
  SplitData.refines hS h (href.isCellDecomposition hS h) href.cell_eq
end IsRefinement
public structure IsCrosscutSplit (d : S.SplitData) (R : S.Realization)
    (R' : (S.splitFace d).Realization) : Prop where
  cell_eq : ∀ ⦃σ⦄, σ ∈ S.cells → σ ≠ d.face → R'.cell σ = R.cell σ
  isCrosscut : IsCrosscut (frontier (R.cell d.face)) (R'.cellUnion d.earCells)
    (R.pos d.source) (R.pos d.target)
  isCutPair : IsCutPair (frontier (R.cell d.face)) (R.pos d.source) (R.pos d.target)
    (R.cellUnion d.cells₁) (R.cellUnion d.cells₂)
  cell_face₁ : R'.cell d.face₁ = inside (R.cellUnion d.cells₁ ∪ R'.cellUnion d.earCells)
  cell_face₂ : R'.cell d.face₂ = inside (R.cellUnion d.cells₂ ∪ R'.cellUnion d.earCells)
  cellUnion_earNewCells : R'.cellUnion d.earNewCells =
    R'.cellUnion d.earCells \ {R.pos d.source, R.pos d.target}
  earNonempty : ∀ ⦃σ⦄, σ ∈ d.earNewCells → (R'.cell σ).Nonempty
  earDisjoint : ∀ ⦃σ τ⦄, σ ∈ d.earNewCells → τ ∈ d.earNewCells → σ ≠ τ →
    Disjoint (R'.cell σ) (R'.cell τ)
  closure_earVertex : ∀ ⦃z⦄, z ∈ V(d.ear) → z ≠ d.source → z ≠ d.target →
    closure (R'.cell z) = R'.cell z
  closure_earEdge : ∀ ⦃f a b⦄, d.ear.IsLink f a b →
    closure (R'.cell f) = R'.cell f ∪ (R'.cell a ∪ R'.cell b)
namespace IsCrosscutSplit
theorem cellUnion_cells₁ (hc : d.IsCrosscutSplit R R') :
    R'.cellUnion d.cells₁ = R.cellUnion d.cells₁ :=
  Realization.cellUnion_congr fun _ hσ => hc.cell_eq (d.cells₁_subset hσ) (d.cells₁_ne_face hσ)
theorem cellUnion_cells₂ (hc : d.IsCrosscutSplit R R') :
    R'.cellUnion d.cells₂ = R.cellUnion d.cells₂ :=
  Realization.cellUnion_congr fun _ hσ => hc.cell_eq (d.cells₂_subset hσ) (d.cells₂_ne_face hσ)
theorem cell_earNew_subset (hc : d.IsCrosscutSplit R R') {σ : γ} (hσ : σ ∈ d.earNewCells) :
    R'.cell σ ⊆ R'.cellUnion d.earCells \ {R.pos d.source, R.pos d.target} := by
  rw [← hc.cellUnion_earNewCells]
  exact R'.cell_subset_cellUnion hσ
theorem frontier_face₁ (hc : d.IsCrosscutSplit R R') :
    frontier (R'.cell d.face₁) = R.cellUnion d.cells₁ ∪ R'.cellUnion d.earCells := by
  rw [hc.cell_face₁]
  exact hc.isCrosscut.frontier_side (fun _ hs => jordan_curve_theorem hs) hc.isCutPair
theorem frontier_face₂ (hc : d.IsCrosscutSplit R R') :
    frontier (R'.cell d.face₂) = R.cellUnion d.cells₂ ∪ R'.cellUnion d.earCells := by
  rw [hc.cell_face₂]
  exact hc.isCrosscut.frontier_side (fun _ hs => jordan_curve_theorem hs) hc.isCutPair.symm
theorem disjoint_faces (hc : d.IsCrosscutSplit R R') :
    Disjoint (R'.cell d.face₁) (R'.cell d.face₂) := by
  rw [hc.cell_face₁, hc.cell_face₂]
  exact hc.isCrosscut.disjoint_sides (fun _ hs => jordan_curve_theorem hs) hc.isCutPair
theorem disjoint_face₁_earNew (hc : d.IsCrosscutSplit R R') {σ : γ} (hσ : σ ∈ d.earNewCells) :
    Disjoint (R'.cell d.face₁) (R'.cell σ) := by
  rw [hc.cell_face₁]
  exact (hc.isCrosscut.disjoint_side_crosscut (fun _ hs => jordan_curve_theorem hs)
    hc.isCutPair).mono_right (hc.cell_earNew_subset hσ)
theorem disjoint_face₂_earNew (hc : d.IsCrosscutSplit R R') {σ : γ} (hσ : σ ∈ d.earNewCells) :
    Disjoint (R'.cell d.face₂) (R'.cell σ) := by
  rw [hc.cell_face₂]
  exact (hc.isCrosscut.disjoint_side_crosscut (fun _ hs => jordan_curve_theorem hs)
    hc.isCutPair.symm).mono_right (hc.cell_earNew_subset hσ)
theorem isRefinement (hc : d.IsCrosscutSplit R R') (hJ : R.IsFaceJordan) :
    d.IsRefinement R R' where
  cell_eq := hc.cell_eq
  cell_face := by
    calc R.cell d.face = inside (frontier (R.cell d.face)) := hJ.cell_eq_inside d.face_mem
      _ = inside (R.cellUnion d.cells₁ ∪ R'.cellUnion d.earCells) ∪
            inside (R.cellUnion d.cells₂ ∪ R'.cellUnion d.earCells) ∪
            (R'.cellUnion d.earCells \ {R.pos d.source, R.pos d.target}) :=
          hc.isCrosscut.inside_eq_split (fun _ hs => jordan_curve_theorem hs) hc.isCutPair
            hc.isCrosscut.hasArcCollars
      _ = R'.cell d.face₁ ∪ R'.cell d.face₂ ∪ R'.cellUnion d.earNewCells := by
          rw [hc.cell_face₁, hc.cell_face₂, hc.cellUnion_earNewCells]
  nonempty := by
    rintro σ (hσ | (rfl | rfl))
    · exact hc.earNonempty hσ
    · rw [hc.cell_face₁]
      exact hc.isCrosscut.side_nonempty (fun _ hs => jordan_curve_theorem hs) hc.isCutPair
    · rw [hc.cell_face₂]
      exact hc.isCrosscut.side_nonempty (fun _ hs => jordan_curve_theorem hs) hc.isCutPair.symm
  disjoint := by
    rintro σ τ (hσ | (rfl | rfl)) (hτ | (rfl | rfl)) hne
    · exact hc.earDisjoint hσ hτ hne
    · exact (hc.disjoint_face₁_earNew hσ).symm
    · exact (hc.disjoint_face₂_earNew hσ).symm
    · exact hc.disjoint_face₁_earNew hτ
    · exact absurd rfl hne
    · exact hc.disjoint_faces
    · exact hc.disjoint_face₂_earNew hτ
    · exact hc.disjoint_faces.symm
    · exact absurd rfl hne
  closure_earVertex := hc.closure_earVertex
  closure_earEdge := hc.closure_earEdge
  closure_face₁ := by
    rw [hc.cell_face₁, hc.cellUnion_cells₁,
      hc.isCrosscut.closure_side (fun _ hs => jordan_curve_theorem hs) hc.isCutPair]
    simp only [Set.union_assoc, Set.union_comm]
  closure_face₂ := by
    rw [hc.cell_face₂, hc.cellUnion_cells₂,
      hc.isCrosscut.closure_side (fun _ hs => jordan_curve_theorem hs) hc.isCutPair.symm]
    simp only [Set.union_assoc, Set.union_comm]
theorem isFaceJordan (hc : d.IsCrosscutSplit R R') (hJ : R.IsFaceJordan) : R'.IsFaceJordan where
  isJordanCurve := by
    intro F hF
    rw [splitFace_faces] at hF
    rcases hF with rfl | rfl | ⟨hFc, hFf⟩
    · rw [hc.frontier_face₁]; exact hc.isCrosscut.isJordanCurve_union hc.isCutPair
    · rw [hc.frontier_face₂]; exact hc.isCrosscut.isJordanCurve_union hc.isCutPair.symm
    · rw [hc.cell_eq (S.mem_cells_of_mem_faces hFc) hFf]; exact hJ.isJordanCurve hFc
  cell_eq_inside := by
    intro F hF
    rw [splitFace_faces] at hF
    rcases hF with rfl | rfl | ⟨hFc, hFf⟩
    · rw [hc.frontier_face₁]; exact hc.cell_face₁
    · rw [hc.frontier_face₂]; exact hc.cell_face₂
    · rw [hc.cell_eq (S.mem_cells_of_mem_faces hFc) hFf]; exact hJ.cell_eq_inside hFc
theorem isCellDecomposition_and_isFaceJordan (hc : d.IsCrosscutSplit R R')
    (hS : S.CombInvariants) {D : Set Plane} (h : R.IsCellDecomposition D)
    (hJ : R.IsFaceJordan) :
    R'.IsCellDecomposition D ∧ R'.IsFaceJordan ∧ R'.Refines R d.parent :=
  ⟨(hc.isRefinement hJ).isCellDecomposition hS h, hc.isFaceJordan hJ,
    (hc.isRefinement hJ).refines hS h⟩
end IsCrosscutSplit
end SplitData
end CellStructure
end Schoenflies
end


namespace OAI.CD_SM
open scoped Classical Topology
public def m3 : Prop := Schoenflies.CrosscutSplitsRegion
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m3
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1.H2 :=
  fun hk h a0 a1 => h a0 a1 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1
end
