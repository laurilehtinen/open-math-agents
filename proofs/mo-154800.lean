import OMAStatements.S_mo_154800

open OMA.S_mo_154800

namespace MO154800Proof

private lemma scale_antitone {H : Type*} [Order.Frame H] {a : ℚ → H}
    (ha : ∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤) :
    Antitone a := by
  intro p q hpq
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · have hloc := ha p q hlt
    have h1 : a q = (a q ⊓ a p) ⊔ (a q ⊓ (a q ⇨ ⊥)) := by
      calc a q = a q ⊓ ⊤ := (inf_top_eq (a q)).symm
        _ = a q ⊓ (a p ⊔ (a q ⇨ ⊥)) := by rw [hloc]
        _ = (a q ⊓ a p) ⊔ (a q ⊓ (a q ⇨ ⊥)) := inf_sup_left _ _ _
    have h2 : a q ⊓ (a q ⇨ ⊥) = ⊥ := by
      refine le_antisymm ?_ bot_le
      rw [inf_comm]
      exact le_himp_iff.mp le_rfl
    rw [h2, sup_bot_eq] at h1
    exact h1.trans_le inf_le_right

private lemma cut_eq_top_or_bot {H : Type*} [Order.Frame H]
    (ht : TrivialScales H) {u : ℚ → H} (hu : IsCut u) (q : ℚ) :
    u q = ⊤ ∨ u q = ⊥ := by
  by_cases h : ∃ r : ℚ, q < r ∧ u r ≠ ⊥
  · obtain ⟨r, hqr, hr⟩ := h
    let s : ℚ := (q + r) / 2
    have hqs : q < s := by dsimp [s]; linarith
    have hsr : s < r := by dsimp [s]; linarith
    have hs : u s = ⊤ := (ht u hu.located s r hsr).resolve_right hr
    left
    refine top_unique ?_
    rw [hu.rounded q, ← hs]
    exact le_iSup (fun t : {t : ℚ // q < t} => u t.1) ⟨s, hqs⟩
  · push Not at h
    right
    refine le_antisymm ?_ bot_le
    rw [hu.rounded q]
    exact iSup_le fun r => le_of_eq (h r.1 r.2)

private lemma forward {H : Type*} [Order.Frame H] (ht : TrivialScales H) :
    ∀ u v : ℚ → H, IsCut u → IsCut v →
      (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤ →
      ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤) := by
  intro u v hu hv hneq
  have hex : ∃ q : ℚ, u q ≠ v q := by
    by_contra hall
    push Not at hall
    apply hneq
    refine top_unique (le_iInf fun q => ?_)
    rw [hall q, himp_self, inf_idem]
  obtain ⟨q, hq⟩ := hex
  refine ⟨q, ?_⟩
  rcases cut_eq_top_or_bot ht hu q with huq | huq <;>
  rcases cut_eq_top_or_bot ht hv q with hvq | hvq
  · exact (hq (huq.trans hvq.symm)).elim
  · exact Or.inl ⟨huq, fun h => hq (huq.trans h.symm)⟩
  · exact Or.inr ⟨hvq, fun h => hq (h.trans hvq.symm)⟩
  · exact (hq (huq.trans hvq.symm)).elim

private lemma isCut_std {H : Type*} [Order.Frame H] (p₀ : ℚ) :
    IsCut (fun q : ℚ => if q < p₀ then (⊤ : H) else ⊥) where
  inhabited := by
    refine top_unique ?_
    have hlt : p₀ - 1 < p₀ := by linarith
    calc (⊤ : H) = (if p₀ - 1 < p₀ then (⊤ : H) else ⊥) := by simp [hlt]
      _ ≤ ⨆ q : ℚ, (if q < p₀ then (⊤ : H) else ⊥) :=
        le_iSup (fun q : ℚ => if q < p₀ then (⊤ : H) else ⊥) (p₀ - 1)
  proper := by
    refine top_unique ?_
    calc (⊤ : H) = (⊥ : H) ⇨ ⊥ := himp_self.symm
      _ = (if p₀ < p₀ then (⊤ : H) else ⊥) ⇨ ⊥ := by simp
      _ ≤ ⨆ q : ℚ, ((if q < p₀ then (⊤ : H) else ⊥) ⇨ ⊥) :=
        le_iSup (fun q : ℚ => (if q < p₀ then (⊤ : H) else ⊥) ⇨ ⊥) p₀
  rounded q := by
    by_cases hq : q < p₀
    · rw [if_pos hq]
      refine le_antisymm ?_ le_top
      let s : ℚ := (q + p₀) / 2
      have hqs : q < s := by dsimp [s]; linarith
      have hsp : s < p₀ := by dsimp [s]; linarith
      calc (⊤ : H) = (if s < p₀ then (⊤ : H) else ⊥) := by simp [hsp]
        _ ≤ ⨆ r : {r : ℚ // q < r}, (if r.1 < p₀ then (⊤ : H) else ⊥) :=
          le_iSup (fun r : {r : ℚ // q < r} => if r.1 < p₀ then (⊤ : H) else ⊥) ⟨s, hqs⟩
    · rw [if_neg hq]
      refine le_antisymm bot_le (iSup_le fun r => ?_)
      have hr : ¬ (r.1 < p₀) := by linarith [r.2]
      rw [if_neg hr]
  located p q hpq := by
    by_cases hp : p < p₀
    · simp [hp]
    · have hq : ¬ (q < p₀) := by linarith
      simp [hq]

private lemma backward {H : Type*} [Order.Frame H]
    (hsep : ∀ u v : ℚ → H, IsCut u → IsCut v →
      (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤ →
      ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤)) :
    TrivialScales H := by
  intro a ha p₀ q₀ hpq
  by_contra hnot
  push Not at hnot
  obtain ⟨hap, haq⟩ := hnot
  have ha_anti : Antitone a := scale_antitone ha
  let b : ℚ → H := fun r => if r < p₀ then ⊤ else if r ≤ q₀ then a r else ⊥
  have hb_loc : ∀ x y : ℚ, x < y → b x ⊔ (b y ⇨ ⊥) = ⊤ := by
    intro x y hxy
    by_cases hx : x < p₀
    · simp [b, hx]
    · by_cases hy : y ≤ q₀
      · have hx' : x ≤ q₀ := le_trans (le_of_lt hxy) hy
        have hy' : ¬ (y < p₀) := by linarith
        simpa [b, hx, hx', hy, hy'] using ha x y hxy
      · have hy' : ¬ (y < p₀) := by linarith
        simp [b, hy, hy']
  have hb_anti : Antitone b := scale_antitone hb_loc
  let u : ℚ → H := fun q => ⨆ r : {r : ℚ // q < r}, b r.1
  have hu : IsCut u :=
    { inhabited := by
        refine top_unique ?_
        have h1 : p₀ - 2 < p₀ - 1 := by linarith
        have h2 : p₀ - 1 < p₀ := by linarith
        calc (⊤ : H) = b (p₀ - 1) := by simp [b, h2]
          _ ≤ u (p₀ - 2) := le_iSup (fun r : {r : ℚ // p₀ - 2 < r} => b r.1) ⟨p₀ - 1, h1⟩
          _ ≤ ⨆ q, u q := le_iSup u (p₀ - 2)
      proper := by
        refine top_unique ?_
        have hu0 : u (q₀ + 1) = ⊥ := by
          refine le_antisymm (iSup_le fun r => ?_) bot_le
          have hr1 : ¬ (r.1 < p₀) := by linarith [r.2]
          have hr2 : ¬ (r.1 ≤ q₀) := by linarith [r.2]
          simp [b, hr1, hr2]
        calc (⊤ : H) = (⊥ : H) ⇨ ⊥ := himp_self.symm
          _ = u (q₀ + 1) ⇨ ⊥ := by rw [hu0]
          _ ≤ ⨆ q, (u q ⇨ ⊥) := le_iSup (fun q => u q ⇨ ⊥) (q₀ + 1)
      rounded := fun q => by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun r => ?_
          let s : ℚ := (q + r.1) / 2
          have hqs : q < s := by dsimp [s]; linarith [r.2]
          have hsr : s < r.1 := by dsimp [s]; linarith [r.2]
          exact le_trans (le_iSup (fun t : {t : ℚ // s < t} => b t.1) ⟨r.1, hsr⟩)
            (le_iSup (fun s' : {s' : ℚ // q < s'} => u s'.1) ⟨s, hqs⟩)
        · refine iSup_le fun r => iSup_le fun s => ?_
          exact le_iSup (fun t : {t : ℚ // q < t} => b t.1) ⟨s.1, lt_trans r.2 s.2⟩
      located := fun x y hxy => by
        refine top_unique ?_
        let x' : ℚ := (2 * x + y) / 3
        let y' : ℚ := (x + 2 * y) / 3
        have hxx' : x < x' := by dsimp [x']; linarith
        have hx'y' : x' < y' := by dsimp [x', y']; linarith
        have hy'y : y' < y := by dsimp [y']; linarith
        have h1 : b x' ≤ u x := le_iSup (fun r : {r : ℚ // x < r} => b r.1) ⟨x', hxx'⟩
        have h2 : u y ≤ b y' := iSup_le fun r => hb_anti (le_of_lt (lt_trans hy'y r.2))
        have h3 : (b y' ⇨ ⊥) ≤ (u y ⇨ ⊥) := himp_le_himp_right h2
        calc (⊤ : H) = b x' ⊔ (b y' ⇨ ⊥) := (hb_loc x' y' hx'y').symm
          _ ≤ u x ⊔ (u y ⇨ ⊥) := sup_le_sup h1 h3 }
  let v : ℚ → H := fun q => if q < p₀ then ⊤ else ⊥
  have hv : IsCut v := isCut_std p₀
  have hneq : (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤ := by
    intro htop
    have hp0_le : ⊤ ≤ (u p₀ ⇨ v p₀) ⊓ (v p₀ ⇨ u p₀) := by
      rw [← htop]; exact iInf_le (fun q => (u q ⇨ v q) ⊓ (v q ⇨ u q)) p₀
    have huv : u p₀ ≤ v p₀ := by
      have h1 : ⊤ ≤ u p₀ ⇨ v p₀ := le_trans hp0_le inf_le_left
      simpa using le_himp_iff.mp h1
    have hvp0 : v p₀ = ⊥ := by simp [v]
    have hbq0 : b q₀ = a q₀ := by
      have h1 : ¬ (q₀ < p₀) := by linarith
      simp [b, h1]
    have haq_le : a q₀ ≤ ⊥ := by
      calc a q₀ = b q₀ := hbq0.symm
        _ ≤ u p₀ := le_iSup (fun r : {r : ℚ // p₀ < r} => b r.1) ⟨q₀, hpq⟩
        _ ≤ v p₀ := huv
        _ = ⊥ := hvp0
    exact haq (le_antisymm haq_le bot_le)
  obtain ⟨q, hq⟩ := hsep u v hu hv hneq
  have hu_top : ∀ r : ℚ, r < p₀ → u r = ⊤ := by
    intro r hr
    refine top_unique ?_
    let s : ℚ := (r + p₀) / 2
    have hrs : r < s := by dsimp [s]; linarith
    have hsp : s < p₀ := by dsimp [s]; linarith
    calc (⊤ : H) = b s := by simp [b, hsp]
      _ ≤ u r := le_iSup (fun t : {t : ℚ // r < t} => b t.1) ⟨s, hrs⟩
  have hu_ntop : ∀ r : ℚ, p₀ ≤ r → u r ≠ ⊤ := by
    intro r hr htop
    have hbp0 : b p₀ = a p₀ := by simp [b, le_of_lt hpq]
    have hle : u r ≤ a p₀ := by
      refine iSup_le fun s => ?_
      rw [← hbp0]
      exact hb_anti (le_trans hr (le_of_lt s.2))
    rw [htop] at hle
    exact hap (top_unique hle)
  have hbot_ne_top : (⊥ : H) ≠ ⊤ := by
    intro h
    exact hap (top_unique (h ▸ bot_le))
  by_cases hqp : q < p₀
  · have huq : u q = ⊤ := hu_top q hqp
    have hvq : v q = ⊤ := by simp [v, hqp]
    rcases hq with ⟨_, hvn⟩ | ⟨_, hun⟩
    · exact hvn hvq
    · exact hun huq
  · have hge : p₀ ≤ q := not_lt.mp hqp
    have hun : u q ≠ ⊤ := hu_ntop q hge
    have hvq : v q = ⊥ := by simp [v, hqp]
    rcases hq with ⟨hut, _⟩ | ⟨hvt, _⟩
    · exact hun hut
    · exact hbot_ne_top (hvq.symm.trans hvt)

end MO154800Proof

theorem OMA.solution : type_of% @OMA.S_mo_154800.main := by
  intro H _
  exact ⟨MO154800Proof.forward, MO154800Proof.backward⟩
