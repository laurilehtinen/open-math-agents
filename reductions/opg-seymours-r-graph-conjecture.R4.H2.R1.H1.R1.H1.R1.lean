import OMAReductions.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1
import Mathlib

-- Reduction opg-seymours-r-graph-conjecture.R4.H2.R1.H1.R1.H1.R1 of Seymour's r-graph conjecture
-- Adapted from jtraverso/goldberg-seymour (Apache-2.0, Juan Pablo Traverso Gianini, 2026)
-- Credit: @laurilehtinen

namespace OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1_H1_R1

open Classical Set Equiv
open scoped Finset

def H1 : Prop :=
  ∀ {V ι:Type} [Fintype V] [Fintype ι] (u w:ι→V) (s:Finset ι) k e,let I i x:=u i=x∨w i=x;let J i x y:=u i=x∧w i=y∨u i=y∧w i=x;let M c x a:=∀ i∈s,I i x→c i≠a;let N c x a b:=M c x a∨M c x b;let P c:=∀ i∈s,∀ j∈s,i≠j→∀ x,I i x→I j x→c i≠c j;let E c X:=∀ x∈X,∀ y∈X,x≠y→∀ a,¬(M c x a∧M c y a);let clo c U:={x|∀ W:Set V,U⊆W→(∀ i∈s,(u i∈W↔w i∉W)→∀ z∈W,¬M c z (c i))→x∈W};let CP c a b p m:=InjOn p (Iic m)∧∀ l < m,∃ i∈s,J i (p l) (p (l+1))∧(c i=a∨c i=b);let Ear c a b X p m:=CP c a b p m∧p 0∈X∧p m∈X∧∀ l∈Ioo 0 m,p l∉X;let Z c a (δ:ℕ→Fin k) (n:ℕ):Set V:=n.rec (clo c {u e,w e}) fun j X=>clo c (X∪{x|∃ p m,Ear c a (δ j) X p m∧∃ l∈Ioo 0 m,p l=x});let Ex c a b X p m:=CP c a b p m∧0 < m∧p 0∈X∧(∀ l∈Ioc 0 m,p l∉X)∧N c (p m) a b;let sw c a b S i:=if u i∈S then swap a b (c i) else c i;let A c a m:=m=0∨(M c (u e) a∨M c (w e) a)∧7≤(clo c {u e,w e}).ncard;let NB n:=∀ c a δ,P c→A c a n→∀ i ≤ n,E c (Z c a δ i);(∀ i,u i≠w i)→(∀ x,#(Finset.univ.filter (I · x)) < k)→(¬∃ c:ι→Fin k,P c∧∀ i∈s,∀ x,I i x→I e x→c i≠c e)→e∉s→NB 0→(∀ n c a δ U α,let T:=Z c a δ n;let Q c':=∀ y r',Ex c' a (δ n) T y r'→∃ z r,Ex c a (δ n) T z r∧z 0=y 0;NB n→P c→A c a n→(∃ z∈T,M c z a)→(∀ z∈T,¬M c z (δ n))→α≠a→T⊆U→(∀ β p m,CP c α β p m→0 < m→N c (p 0) α β→N c (p m) α β→(∀ l ≤ m,p l∉U)→((∃ z∈T,M c z α)∨α≠β∧α≠δ n∧∃ γ,γ≠a∧γ≠α∧γ≠β∧(∃ z∈T,M c z γ)∧∀ i∈s,c i=α∨c i=γ→(u i∉U↔w i∉U))→Q (sw c α β (p '' Iic m))))

def H2 : Prop :=
  ∀ {V ι:Type} [Fintype V] [Fintype ι] (u w:ι→V) (s:Finset ι) k e,let I i x:=u i=x∨w i=x;let J i x y:=u i=x∧w i=y∨u i=y∧w i=x;let M c x a:=∀ i∈s,I i x→c i≠a;let N c x a b:=M c x a∨M c x b;let P c:=∀ i∈s,∀ j∈s,i≠j→∀ x,I i x→I j x→c i≠c j;let E c X:=∀ x∈X,∀ y∈X,x≠y→∀ a,¬(M c x a∧M c y a);let clo c U:={x|∀ W:Set V,U⊆W→(∀ i∈s,(u i∈W↔w i∉W)→∀ z∈W,¬M c z (c i))→x∈W};let CP c a b p m:=InjOn p (Iic m)∧∀ l < m,∃ i∈s,J i (p l) (p (l+1))∧(c i=a∨c i=b);let Ear c a b X p m:=CP c a b p m∧p 0∈X∧p m∈X∧∀ l∈Ioo 0 m,p l∉X;let Z c a (δ:ℕ→Fin k) (n:ℕ):Set V:=n.rec (clo c {u e,w e}) fun j X=>clo c (X∪{x|∃ p m,Ear c a (δ j) X p m∧∃ l∈Ioo 0 m,p l=x});let Ex c a b X p m:=CP c a b p m∧0 < m∧p 0∈X∧(∀ l∈Ioc 0 m,p l∉X)∧N c (p m) a b;let sw c a b S i:=if u i∈S then swap a b (c i) else c i;let A c a m:=m=0∨(M c (u e) a∨M c (w e) a)∧7≤(clo c {u e,w e}).ncard;let NB n:=∀ c a δ,P c→A c a n→∀ i ≤ n,E c (Z c a δ i);(∀ i,u i≠w i)→(∀ x,#(Finset.univ.filter (I · x)) < k)→(¬∃ c:ι→Fin k,P c∧∀ i∈s,∀ x,I i x→I e x→c i≠c e)→e∉s→NB 0→(∀ n c a δ U α,let T:=Z c a δ n;let Q c':=∀ y r',Ex c' a (δ n) T y r'→∃ z r,Ex c a (δ n) T z r∧z 0=y 0;NB n→P c→A c a n→(∃ z∈T,M c z a)→(∀ z∈T,¬M c z (δ n))→α≠a→T⊆U→(E c U→∀ p m γ' γ,Ex c α (δ n) U p m→p 0∉T→M c (u e) γ'→γ'≠a→(∀ q r,CP (sw c α γ' Uᶜ) γ' (δ n) q r→q 0=p 0→q r∉T)→M c (p 0) γ→(∀ i∈s,(u i∈U↔w i∉U)→c i≠α∧c i≠γ∧c i≠γ')→Q (sw (sw c α γ Uᶜ) γ (δ n) (p '' Iic m))))

theorem main : H1 → H2 → OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1.H1 := by
  intro h1 h2 V ι _ _ u w s k e
  dsimp only
  intro hloop hdeg hno he hnb0 n c a δ U α hNB hc hadm hz hnoδ hα hTU
  exact ⟨h1 u w s k e hloop hdeg hno he hnb0 n c a δ U α hNB hc hadm hz hnoδ hα hTU,
         h2 u w s k e hloop hdeg hno he hnb0 n c a δ U α hNB hc hadm hz hnoδ hα hTU⟩

end OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1_H1_R1
