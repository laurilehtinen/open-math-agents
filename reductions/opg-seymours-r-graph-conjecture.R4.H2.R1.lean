import OMAReductions.R_opg_seymours_r_graph_conjecture_R4
import Mathlib

-- Reduction opg-seymours-r-graph-conjecture.R4.H2.R1 of Seymour's r-graph conjecture
-- Adapted from jtraverso/goldberg-seymour (Apache-2.0, Juan Pablo Traverso Gianini, 2026)
-- Credit: @laurilehtinen

namespace OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1

open Classical Set
open scoped Finset

def H1 : Prop :=
  ∀ {V ι:Type} [Fintype V] [Fintype ι] (u w:ι→V) (s:Finset ι) k e,
let I i x:=u i=x∨w i=x
let J i x y:=u i=x∧w i=y∨u i=y∧w i=x
let M c x a:=∀ i∈s,I i x→c i≠a
let P c:=∀ i∈s,∀ j∈s,i≠j→∀ x,I i x→I j x→c i≠c j
let E c X:=∀ x∈X,∀ y∈X,x≠y→∀ a,¬(M c x a∧M c y a)
let clo c U:={x|∀ W:Set V,U⊆W→(∀ i∈s,(u i∈W↔w i∉W)→∀ z∈W,¬M c z (c i))→x∈W}
let CP c a b p m:=InjOn p (Iic m)∧∀ l < m,∃ i∈s,J i (p l) (p (l+1))∧(c i=a∨c i=b)
let Ear c a b X p m:=CP c a b p m∧p 0∈X∧p m∈X∧∀ l∈Ioo 0 m,p l∉X
let stg c a (δ:ℕ→Fin k) (n:ℕ):Set V:=n.rec (clo c {u e,w e}) fun j X=>clo c (X∪{x|∃ p m,Ear c a (δ j) X p m∧∃ l∈Ioo 0 m,p l=x})
let Adm c a m:=m=0∨(M c (u e) a∨M c (w e) a)∧7≤(clo c {u e,w e}).ncard
let NB n:=∀ c a δ,P c→Adm c a n→∀ i ≤ n,E c (stg c a δ i)
(∀ i,u i≠w i)→(∀ x,#(Finset.univ.filter (I · x)) < k)→(¬∃ c:ι→Fin k,P c∧∀ i∈s,∀ x,I i x→I e x→c i≠c e)→e∉s→NB 0→∀ n,NB n

def H2 : Prop :=
  ∀ {V ι:Type} [Fintype V] [Fintype ι] (u w:ι→V) (s:Finset ι) k e,
let I i x:=u i=x∨w i=x
let J i x y:=u i=x∧w i=y∨u i=y∧w i=x
let M c x a:=∀ i∈s,I i x→c i≠a
let P c:=∀ i∈s,∀ j∈s,i≠j→∀ x,I i x→I j x→c i≠c j
let E c X:=∀ x∈X,∀ y∈X,x≠y→∀ a,¬(M c x a∧M c y a)
let clo c U:={x|∀ W:Set V,U⊆W→(∀ i∈s,(u i∈W↔w i∉W)→∀ z∈W,¬M c z (c i))→x∈W}
let CP c a b p m:=InjOn p (Iic m)∧∀ l < m,∃ i∈s,J i (p l) (p (l+1))∧(c i=a∨c i=b)
let Ear c a b X p m:=CP c a b p m∧p 0∈X∧p m∈X∧∀ l∈Ioo 0 m,p l∉X
let stg c a (δ:ℕ→Fin k) (n:ℕ):Set V:=n.rec (clo c {u e,w e}) fun j X=>clo c (X∪{x|∃ p m,Ear c a (δ j) X p m∧∃ l∈Ioo 0 m,p l=x})
let Adm c a m:=m=0∨(M c (u e) a∨M c (w e) a)∧7≤(clo c {u e,w e}).ncard
let NB n:=∀ c a δ,P c→Adm c a n→∀ i ≤ n,E c (stg c a δ i)
(∀ i,u i≠w i)→(∀ x,#(Finset.univ.filter (I · x)) < k)→(¬∃ c:ι→Fin k,P c∧∀ i∈s,∀ x,I i x→I e x→c i≠c e)→e∉s→NB 0→(∀ n,NB n)→∀ c:ι→Fin k,P c→7≤(clo c {u e,w e}).ncard→∃ X:Finset V,u e∈X∧w e∈X∧E c (X:Set V)∧(∀ i∈s,(u i∈X↔w i∉X)→∀ z∈X,¬M c z (c i))∧∀ b:Fin k,#(s.filter fun i=>(u i∈X↔w i∉X)∧c i=b)≤1

theorem main : H1 → H2 → OMA.R_opg_seymours_r_graph_conjecture_R4.H2 := by
  intro h1 h2 V ι _ _ u w s k e
  dsimp only
  intro hloop hdeg hno he hnb0
  have hnb := h1 u w s k e hloop hdeg hno he (fun c a δ hc _ i hi => by
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; exact hnb0 c hc)
  exact h2 u w s k e hloop hdeg hno he (fun c a δ hc _ i hi => by
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; exact hnb0 c hc) hnb

end OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1
