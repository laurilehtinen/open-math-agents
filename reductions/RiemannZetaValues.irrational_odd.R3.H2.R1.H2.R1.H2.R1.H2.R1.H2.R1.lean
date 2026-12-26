import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Map ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X : Site} {Y : Site} {Z : Site}
namespace Geom
variable (f : Geom X Y) {A : Y.pt → Type*} {B : Y.pt → Type*}
theorem pull_hasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) [ha : a.HasMul] :
    (f.pullSheets a).HasMul where
  one := f.pull_global ha.one
  mul := f.pull_map₂ ha.mul
theorem pull_hasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B)
    [h : a.HasSMul b] :
    (f.pullSheets a).HasSMul (f.pullSheets b) where
  smul := f.pull_map₂ h.smul
public def pullRing (R : RingSh Y) : RingSh X where
  stalk p := R (f p)
  sheets := f.pullSheets R.sheets
  good_zero := f.pull_global R.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive R.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive R.sheets).neg h
  good_one := f.pull_global R.sheets.global_one _
  good_mul := fun h h' ↦ (f.pull_hasMul R.sheets).mul h h'
public def pullMod {R : RingSh Y} (M : ModSh R) : ModSh (f.pullRing R) where
  stalk p := M (f p)
  instModule p := M.instModule (f p)
  sheets := f.pullSheets M.sheets
  good_zero := f.pull_global M.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive M.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive M.sheets).neg h
  good_smul := fun h h' ↦ (f.pull_hasSMul R.sheets M.sheets).smul h h'
end Geom
variable {f : Geom X Y} {g : Geom Y Z}
public structure RingSh.Map (f : Geom X Y) (S : RingSh Y) (R : RingSh X) where
  stalk (p : X.pt) : S (f p) →+* R p
  good : (f.pullSheets S.sheets).Map R.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Map.ext.{_w0,_w1,_w2,_w3} : ∀ {X : OAI.NumberTheory.Transcendence.Site.{_w0}} {Y : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} X Y} {S : OAI.NumberTheory.Transcendence.RingSh.{_w1, _w2} Y} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w3} X} {x y : OAI.NumberTheory.Transcendence.RingSh.Map.{_w0, _w1, _w2, _w3} f S R}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Map.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.RingSh.Map.stalk.{_w0, _w1, _w2, _w3} y) → Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Map.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {X : OAI.NumberTheory.Transcendence.Site.{_w0}} {Y : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} X Y} {S : OAI.NumberTheory.Transcendence.RingSh.{_w1, _w2} Y} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w3} X} {x y : OAI.NumberTheory.Transcendence.RingSh.Map.{_w0, _w1, _w2, _w3} f S R}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Map.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.RingSh.Map.stalk.{_w0, _w1, _w2, _w3} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.ext; exact _h⟩
variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}
public structure ModSh.Map (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) where
  stalk (p : X.pt) : N (f p) →ₛₗ[φ.stalk p] M p
  good : (f.pullSheets N.sheets).Map M.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Map.ext.{_w0,_w1,_w2,_w3,_w4,_w5} : ∀ {X : OAI.NumberTheory.Transcendence.Site.{_w0}} {Y : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} X Y} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} X} {S : OAI.NumberTheory.Transcendence.RingSh.{_w1, _w3} Y} {φ : OAI.NumberTheory.Transcendence.RingSh.Map.{_w0, _w1, _w3, _w2} f S R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w1, _w3, _w4} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w2, _w5} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Map.{_w0, _w1, _w2, _w3, _w4, _w5} φ N M}, Eq.{max (max (_w0 + 1) (_w4 + 1)) (_w5 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Map.stalk.{_w0, _w1, _w2, _w3, _w4, _w5} x) (OAI.NumberTheory.Transcendence.ModSh.Map.stalk.{_w0, _w1, _w2, _w3, _w4, _w5} y) → Eq.{max (max (_w0 + 1) (_w4 + 1)) (_w5 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Map.ext_iff.{_w0,_w1,_w2,_w3,_w4,_w5} : ∀ {X : OAI.NumberTheory.Transcendence.Site.{_w0}} {Y : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} X Y} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} X} {S : OAI.NumberTheory.Transcendence.RingSh.{_w1, _w3} Y} {φ : OAI.NumberTheory.Transcendence.RingSh.Map.{_w0, _w1, _w3, _w2} f S R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w1, _w3, _w4} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w2, _w5} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Map.{_w0, _w1, _w2, _w3, _w4, _w5} φ N M}, Eq.{max (max (_w0 + 1) (_w4 + 1)) (_w5 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w4 + 1)) (_w5 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Map.stalk.{_w0, _w1, _w2, _w3, _w4, _w5} x) (OAI.NumberTheory.Transcendence.ModSh.Map.stalk.{_w0, _w1, _w2, _w3, _w4, _w5} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.ext; exact _h⟩
namespace RingSh.Map
public instance : CoeFun (Map f S R) (fun _ ↦ ∀ p, S (f p) →+* R p) := ⟨stalk⟩
variable (φ : Map f S R)
public abbrev toHom : (f.pullRing S).Hom R where
  stalk := φ
  good := φ.good
public abbrev ofHom (h : (f.pullRing S).Hom R) : Map f S R where
  stalk := h
  good := h.good
public def rawMap : S.Raw →+* R.Raw where
  toFun s p := φ p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (φ p) _ _
  map_mul' _ _ := funext fun p ↦ map_mul (φ p) _ _
  map_zero' := funext fun p ↦ map_zero (φ p)
  map_one' := funext fun p ↦ map_one (φ p)
lemma rawMap_apply (s : S.Raw) (p : X.pt) : φ.rawMap s p = φ p (s (f p)) := rfl
public def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) : S q →+* R p :=
  h ▸ φ p
lemma stalk'_rfl (p : X.pt) : φ.stalk' p _ rfl = φ p := rfl
lemma rawMap_apply' (s : S.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    φ.rawMap s p = φ.stalk' p q h (s q) := by
  subst q; rfl
lemma ext_raw {φ ψ : Map f S R} (h : ∀ s, φ.rawMap s = ψ.rawMap s) : φ = ψ := by
  classical
  apply Map.ext; funext p; ext v
  let s := Function.update (0 : S.Raw) (f p) v
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p
public def comp (ψ : Map g T S) : Map (g.comp f) T R where
  stalk p := (φ p).comp (ψ (f p))
  good := ψ.good.pull_trans φ.good
lemma comp_stalk (ψ : Map g T S) (p : X.pt) :
    φ.comp ψ p = (φ p).comp (ψ (f p)) := rfl
@[simp] lemma comp_rawMap_apply (ψ : Map g T S) (s : T.Raw) :
    (φ.comp ψ).rawMap s = φ.rawMap (ψ.rawMap s) := rfl
public def castBase {f' : Geom X Y} (e : f = f') : Map f' S R := e ▸ φ
@[simp] lemma castBase_rawMap {f' : Geom X Y} (e : f = f') :
    (φ.castBase e).rawMap = φ.rawMap := by
  subst f'; rfl
public def ofId {T : RingSh X} (h : T.Hom R) : Map (Geom.id X) T R where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good
public def toId {T : RingSh X} (h : Map (Geom.id X) T R) : T.Hom R where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he
public def id (R : RingSh X) : Map (Geom.id X) R R := ofId (Hom.id R)
@[simp] lemma id_rawMap : (id R).rawMap = RingHom.id R.Raw := rfl
public def pull (f : Geom X Y) (S : RingSh Y) : Map f S (f.pullRing S) :=
  ofHom (Hom.id _)
end RingSh.Map
variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}
namespace ModSh.Map
public instance : CoeFun (Map φ N M) (fun _ ↦ ∀ p, N (f p) →ₛₗ[φ p] M p) := ⟨stalk⟩
variable (u : Map φ N M)
public def rawMap : N.Raw →ₛₗ[φ.rawMap] M.Raw where
  toFun s p := u p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (u p) _ _
  map_smul' _ _ := funext fun p ↦ (u p).map_smulₛₗ _ _
lemma rawMap_apply (s : N.Raw) (p : X.pt) : u.rawMap s p = u p (s (f p)) := rfl
public def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) :
    N q →ₛₗ[φ.stalk' p q h] M p := by
  subst q; exact u p
lemma stalk'_rfl (p : X.pt) : u.stalk' p _ rfl = u p := rfl
lemma rawMap_apply' (s : N.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    u.rawMap s p = u.stalk' p q h (s q) := by
  subst q; rfl
lemma ext_raw {u v : Map φ N M} (h : ∀ s, u.rawMap s = v.rawMap s) : u = v := by
  classical
  apply Map.ext; funext p; ext w
  let s := Function.update (0 : N.Raw) (f p) w
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p
public def comp (v : Map ψ P N) : Map (φ.comp ψ) P M where
  stalk p := by
    letI : RingHomCompTriple (ψ (f p)) (φ p) ((φ p).comp (ψ (f p))) := ⟨rfl⟩
    exact (LinearMap.comp (σ₁₃ := (φ p).comp (ψ (f p))) (u p) (v (f p)) :
      P (g (f p)) →ₛₗ[(φ p).comp (ψ (f p))] M p)
  good := v.good.pull_trans u.good
lemma comp_stalk_apply (v : Map ψ P N) (p : X.pt) (s : P (g (f p))) :
    u.comp v p s = u p (v (f p) s) := rfl
@[simp] lemma comp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.comp v).rawMap s = u.rawMap (v.rawMap s) := rfl
public def castBase {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) : Map φ' N M := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  exact u
@[simp] lemma castBase_rawMap_apply {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) (s : N.Raw) :
    (u.castBase φ' e h).rawMap s = u.rawMap s := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  rfl
public def compAs (v : Map ψ P N) {g' : Geom X Z} (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) :
    Map χ P M :=
  (u.comp v).castBase χ e h
@[simp] lemma compAs_rawMap_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) (s : P.Raw) :
    (u.compAs v χ e h).rawMap s = u.rawMap (v.rawMap s) :=
  (u.comp v).castBase_rawMap_apply χ e h s
lemma stalk'_eq_of_rawMap {f' : Geom X Y} {φ' : RingSh.Map f' S R}
    (u' : Map φ' N M) (h : ∀ s, u.rawMap s = u'.rawMap s)
    (p : X.pt) (q : Y.pt) (e : f p = q) (e' : f' p = q) (s : N q) :
    u.stalk' p q e s = u'.stalk' p q e' s := by
  classical
  let t := Function.update (0 : N.Raw) q s
  have H := congrFun (h t) p
  rw [u.rawMap_apply' _ _ _ e, u'.rawMap_apply' _ _ _ e'] at H
  simpa only [t, Function.update_self] using H
lemma comp_stalk'_apply (v : Map ψ P N) (p : X.pt) (q : Y.pt) (r : Z.pt)
    (e : f p = q) (e' : g q = r) (s : P r) :
    (u.comp v).stalk' p r ((congrArg g e).trans e') s =
      u.stalk' p q e (v.stalk' q r e' s) := by
  subst q r; rfl
lemma compAs_stalk'_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s))
    (p : X.pt) (q : Y.pt) (r : Z.pt) (e₁ : f p = q) (e₂ : g q = r) (s : P r) :
    (u.compAs v χ e h).stalk' p r (by rw [← e, Geom.comp_pt, e₁, e₂]) s =
      u.stalk' p q e₁ (v.stalk' q r e₂ s) := by
  rw [← u.comp_stalk'_apply]
  exact stalk'_eq_of_rawMap _ _ (u.compAs_rawMap_apply v χ e h) _ _ _ _ _
public def precomp {N' : ModSh S} (h : N'.Hom N) : Map φ N' M where
  stalk p := (u p).comp (h (f p))
  good := u.good.comp (f.pull_map h.good)
public def postcomp {M' : ModSh R} (h : M.Hom M') : Map φ N M' where
  stalk p := (h p).comp (u p)
  good := h.good.comp u.good
@[simp] lemma precomp_stalk {N' : ModSh S} (h : N'.Hom N) (p : X.pt) :
    u.precomp h p = (u p).comp (h (f p)) := rfl
@[simp] lemma postcomp_stalk {M' : ModSh R} (h : M.Hom M') (p : X.pt) :
    u.postcomp h p = (h p).comp (u p) := rfl
@[simp] lemma precomp_rawMap_apply {N' : ModSh S} (h : N'.Hom N) (s : N'.Raw) :
    (u.precomp h).rawMap s = u.rawMap (h.rawMap s) := rfl
@[simp] lemma postcomp_rawMap_apply {M' : ModSh R} (h : M.Hom M') (s : N.Raw) :
    (u.postcomp h).rawMap s = h.rawMap (u.rawMap s) := rfl
public def pull (f : Geom X Y) (N : ModSh S) :
    Map (RingSh.Map.pull f S) N (f.pullMod N) where
  stalk p := (LinearMap.id : N (f p) →ₗ[S (f p)] N (f p))
  good := Sheets.Map.id _
variable {M' : ModSh R}
public def ofId (h : M.Hom M') : Map (RingSh.Map.id R) M M' where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good
public def toId (h : Map (RingSh.Map.id R) M M') : M.Hom M' where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he
public def id (M : ModSh R) : Map (RingSh.Map.id R) M M := ofId (Hom.id M)
@[simp] lemma id_rawMap_apply (s : M.Raw) : (id M).rawMap s = s := rfl
end ModSh.Map
section Sections
variable {D : X.pt → Type*} {E : Y.pt → Type*}
  {d : Sheets D} {e : Sheets E}
namespace RingSh.Map
variable (φ)
public def «over» (h : d.Hom (f.pullSheets e)) : S.Over e →+* R.Over d where
  toFun s := {
    app p x := φ p (s (f p) (h p x))
    map := φ.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (φ _) _ _
  map_mul' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_mul (φ _) _ _
  map_one' := by apply Sheets.Hom.ext; funext p x; exact map_one (φ _)
  map_zero' := by apply Sheets.Hom.ext; funext p x; exact map_zero (φ _)
public def sections : S.Sections →+* R.Sections :=
  φ.over {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }
@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : S.Over e) (p : X.pt) (x : D p) :
    φ.over h s p x = φ p (s (f p) (h p x)) := rfl
@[simp] lemma sections_apply (s : S.Sections) (p : X.pt) (x : Unit) :
    φ.sections s p x = φ p (s (f p) x) := rfl
end RingSh.Map
namespace ModSh.Map
variable (u : Map φ N M)
public def «over» (h : d.Hom (f.pullSheets e)) :
    N.Over e →ₛₗ[φ.over h] M.Over d where
  toFun s := {
    app p x := u p (s (f p) (h p x))
    map := u.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (u _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext p x; exact LinearMap.map_smulₛₗ (u _) _ _
public def sections : N.Sections →ₛₗ[φ.sections] M.Sections :=
  u.over (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }
@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : N.Over e) (p : X.pt) (x : D p) :
    u.over h s p x = u p (s (f p) (h p x)) := rfl
@[simp] lemma sections_apply (s : N.Sections) (p : X.pt) (x : Unit) :
    u.sections s p x = u p (s (f p) x) := rfl
end ModSh.Map
variable {U : X.Obj} {V : Y.Obj}
public def RingSh.Map.sec (φ : RingSh.Map f S R) (h : (f.over V).Sec U) :
    S.Sec V →+* R.Sec U :=
  φ.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }
public def ModSh.Map.sec (u : ModSh.Map φ N M) (h : (f.over V).Sec U) :
    N.Sec V →ₛₗ[φ.sec h] M.Sec U :=
  u.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }
@[simp] lemma RingSh.Map.sec_apply (φ : RingSh.Map f S R) (h : (f.over V).Sec U)
    (s : S.Sec V) (p : X.pt) (x : X.ptOver U p) :
    φ.sec h s p x = φ p (s (f p) (h p x)) := rfl
@[simp] lemma ModSh.Map.sec_apply (u : ModSh.Map φ N M) (h : (f.over V).Sec U)
    (s : N.Sec V) (p : X.pt) (x : X.ptOver U p) :
    u.sec h s p x = u p (s (f p) (h p x)) := rfl
end Sections
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.EtO ===
section
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
open OverPoint
local instance : CategoryTheory.MorphismProperty.IsStableUnderComposition (@Etale : CategoryTheory.MorphismProperty Scheme) where
  comp_mem _ _ hf hg := have : Etale _ := hf; have : Etale _ := hg; inferInstance
variable {X Y Z : Scheme.{0}}
namespace EtSite
variable {U V W : X.EtChart} {ι : Type*}
lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩
lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), a ≫ f i = b ≫ f j →
      a.left ≫ g i = b.left ≫ g j) :
    ∃ l : U.left ⟶ Y, ∀ i, (f i).left ≫ l = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : p ≫ (f i).left = q ≫ (f j).left := pullback.condition
  have e : p ≫ g i = q ≫ g j := hg i j (.of (p ≫ (V i).hom)) ⟨p, rfl⟩
    ⟨q, show q ≫ (V j).hom = p ≫ (V i).hom by
      rw [← (f j).w, ← (f i).w, ← Category.assoc, ← Category.assoc, w]⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (pullback.lift a b h ≫ ·) e
lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.span ≫ a = t.span ≫ b) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]
lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.span ≫ g) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = t.span ≫ g := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = i.2.span ≫ l
  rw [← hu i, hg, span_res, Category.assoc, hl]
lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : g ≫ V.hom = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩
lemma chart_inj {f g : U ⟶ V} (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom),
    t.res f = t.res g) : f = g := by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res, ← span_res, h]
public def chartEquiv (U V : X.EtChart) : (U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e), fun s => by
      obtain ⟨f, h⟩ := (chart_good_iff _).mp s.good
      exact ⟨f, Sheets.Hom.ext h.symm⟩⟩
@[simp] lemma chartEquiv_apply (f : U ⟶ V) (x : X.GeomPt) (t : x.Lift U.hom) :
    chartEquiv U V f x t = t.res f := rfl
variable {D : Y.EtChart} {f : X ⟶ Y}
lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).over D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨i.left ≫ D.fst f, ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))
lemma square_inj {g g' : U.left ⟶ D.left}
    (w : CommSq g U.hom D.hom f) (w' : CommSq g' U.hom D.hom f)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.map w = t.map w') : g = g' :=
  ext_span U fun x t => by rw [← span_map x f w, h, span_map]
lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).over D).Global s ↔ ∃ g : X ⟶ D.left, g ≫ D.hom = f ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩
lemma chart_global_iff (s : ∀ x : X.GeomPt, x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g : X ⟶ V.left, g ≫ V.hom = 𝟙 X ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left, f.w, fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom, Category.comp_id _⟩)⟩
  · rintro ⟨g, w, h⟩ U
    let i : U ⟶ V := ⟨U.hom ≫ g, by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)
end EtSite
namespace OverPoint.Lift
variable {x : X.GeomPt}
section
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
public abbrev spanPt : Y.pt x.O := ⟨t.span⟩
lemma pt_spanPt : f.pt t.spanPt = x.locPoint := Scheme.pt.ext t.span_fac
lemma spanPt_val : t.spanPt.map x.val = t.up.pt := Scheme.pt.ext t.locPt_span
@[simp] lemma support_spanPt : t.spanPt.support = t.up.center := by
  change t.span (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg (· default) t.locPt_span
public def downO : x.O ≃+* t.up.O :=
  RingEquiv.ofBijective _ (bijective_pre t.down)
lemma spanPt_downO : t.spanPt.map t.downO.toRingHom = t.up.locPoint :=
  Scheme.pt.ext (show Sp.map (Sp.pre t.down) ≫ t.span = _ by
    rw [Sp.map_pre]; exact t.down_span)
public def germ : Γ(Y, ⊤) →+* x.O := t.spanPt.evalΓ
lemma germ_def (s : Γ(Y, ⊤)) : t.germ s = Sp.global.symm (t.span.appTop s) := rfl
lemma germ_val (s : Γ(Y, ⊤)) : x.val (t.germ s) = t.up.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, spanPt_val]
@[simp] lemma germ_appTop (s : Γ(X, ⊤)) : t.germ (f.appTop s) = x.germ s := by
  rw [germ, ← Scheme.pt.evalΓ_pt, pt_spanPt, OverPoint.germ]
@[simp] lemma downO_germ (s : Γ(Y, ⊤)) : t.downO (t.germ s) = t.up.germ s := by
  rw [OverPoint.germ, ← t.spanPt_downO, Scheme.pt.evalΓ_map]
  rfl
lemma germ_isUnit (s : Γ(Y, ⊤)) : IsUnit (t.germ s) ↔ t.up.center ∈ Y.basicOpen s := by
  rw [← t.support_spanPt, Scheme.pt.support_basicOpen_iff_evalΓ, germ]
lemma germ_eq_iff (s r : Γ(Y, ⊤)) : t.germ s = t.germ r ↔
    Y.germOs ⊤ t.up.center trivial s = Y.germOs ⊤ t.up.center trivial r := by
  rw [← t.downO.injective.eq_iff, downO_germ, downO_germ, OverPoint.germ_eq_iff]
lemma germ_taut (y : Y.GeomPt) (s : Γ(Y, ⊤)) :
    y.mapO f ((y.taut f).germ s) = y.germ s :=
  (y.taut f).downO_germ s
lemma germ_ext (f : Y ⟶ X) [StrictUniqueLift f] {s r : Γ(Y, ⊤)}
    (h : ∀ (x : X.GeomPt) (t : x.Lift f), t.germ s = t.germ r) : s = r :=
  ext_germ (fun y => by rw [← germ_taut (f := f), h, germ_taut])
end
lemma germ_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) (s : Γ(V.left, ⊤)) :
    (t.res i).germ s = t.germ (i.left.appTop s) := by
  rw [germ_def, span_res]
  rfl
lemma spanPt_map {W : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ W} {u : Z ⟶ X} {v : W ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (t : x.Lift u) (w : CommSq i u v f) :
    (t.map w).spanPt.map (x.mapO f) = i.pt t.spanPt :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.span_map f w t)
lemma germ_map {W : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ W} {u : Z ⟶ X} {v : W ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (t : x.Lift u) (w : CommSq i u v f) (s : Γ(W, ⊤)) :
    x.mapO f ((t.map w).germ s) = t.germ (i.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, spanPt_map, Scheme.pt.evalΓ_pt, germ]
lemma germ_basis (i : x.Idx) (a : x.basis.ring i) :
    (x.basis.pt i).germ (Sp.global a) = x.ofStage i a := by
  rw [germ_def, span_proj]
  change Sp.global.symm ((Sp.map (x.ofStage i)).appTop (Sp.global a)) = _
  rw [Sp.appTop_map_global, RingEquiv.symm_apply_apply]
lemma germ_eq_open {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
    {s r : Γ(Y, ⊤)} (h : t.germ s = t.germ r) :
    ∃ W : Y.Opens, t.up.center ∈ W ∧ W.ι.appTop s = W.ι.appTop r := by
  obtain ⟨W, hw, i, j, he⟩ := Y.presheaf.germ_eq t.up.center
    (U := ⊤) (V := ⊤) trivial trivial s r ((t.germ_eq_iff ..).mp h)
  change Y.Opens at W
  refine ⟨W, hw, ?_⟩
  rw [Scheme.Opens.ι_appTop]
  have hw' : W.ι ''ᵁ ⊤ = W := by simp
  have eq (A : Y.Opens) (e : A = W) :
      let g := Y.presheaf.map (homOfLE (show A ≤ ⊤ from le_top)).op
      g s = g r := by subst A; exact he
  exact eq _ hw'
lemma refine_open {U : X.EtChart} (t : x.Lift U.hom)
    (W : U.left.Opens) (h : t.up.center ∈ W) :
    let V := Scheme.EtChart.of W.ι
    ∃ v : x.Lift (U.join V).hom, v.res (U.joinHom V) = t := by
  obtain ⟨u⟩ := (t.up.nonempty_lift_iff W.ι).mpr (by rw [W.range_ι]; exact h)
  exact ⟨⟨u.hom, (u.fac_assoc _).trans t.fac⟩, Lift.ext u.fac⟩
lemma exists_germ (a : x.O) :
    ∃ (U : X.EtChart) (t : x.Lift U.hom) (s : Γ(U.left, ⊤)), t.germ s = a := by
  obtain ⟨i, a, rfl⟩ := x.exists_ofStage a
  exact ⟨.of (x.basis.map i), x.basis.pt i, _, germ_basis i a⟩
end OverPoint.Lift
namespace EtO
private def classify (s : Γ(X, ⊤)) : X ⟶ Sp (Polynomial ℤ) :=
  Sp.adj.symm (Polynomial.eval₂RingHom (Int.castRingHom _) s)
private lemma classify_X (s : Γ(X, ⊤)) : Sp.adj (classify s) Polynomial.X = s := by
  rw [classify, Equiv.apply_symm_apply]
  exact Polynomial.eval₂_X ..
private lemma classify_eq (s : Γ(X, ⊤)) (f : X ⟶ Sp (Polynomial ℤ))
    (h : s = Sp.adj f Polynomial.X) : classify s = f := by
  apply Sp.adj.injective
  exact Polynomial.ringHom_ext (DFunLike.congr_fun (show
    (Sp.adj (classify s)).comp Polynomial.C = (Sp.adj f).comp Polynomial.C
      from Subsingleton.elim ..)) ((classify_X s).trans h)
lemma glue_germ {U : X.EtChart} (s : ∀ x : X.GeomPt, x.Lift U.hom → x.O)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ r : Γ(V.left, ⊤), ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.germ r) :
    ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r := by
  obtain ⟨g, hg⟩ := EtSite.glue_span (U := U) (fun x t => classify (Sp.global (s x t))) (by
    intro x t
    obtain ⟨V, u, f, e, r, hr⟩ := h x t
    refine ⟨V, u, f, e, classify r, fun y v => classify_eq _ _ ?_⟩
    rw [Sp.adj_comp, classify_X, hr, Lift.germ_def, RingEquiv.apply_symm_apply])
  refine ⟨Sp.adj g Polynomial.X, fun x t => ?_⟩
  rw [Lift.germ_def, ← Sp.adj_comp, ← hg, classify_X, RingEquiv.symm_apply_apply]
end EtO
public def EtOSheets (X : Scheme.{0}) : Sheets (fun x : (EtSite X).pt => x.O) where
  Good {U} s := ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r
  res i _ := by
    rintro ⟨r, hr⟩
    exact ⟨i.left.appTop r, fun x t => (hr _ _).trans (t.germ_res i r)⟩
  locality h := EtO.glue_germ _ h
  exists_good a := by
    obtain ⟨U, t, r, e⟩ := Lift.exists_germ a
    exact ⟨U, t, fun _ v => v.germ r, ⟨r, fun _ _ => rfl⟩, e⟩
  local_eq := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩ x t h
    rw [hr, hr'] at h
    obtain ⟨W, hw, he⟩ := t.germ_eq_open h
    obtain ⟨u, e⟩ := t.refine_open W hw
    let i := U.joinHom (Scheme.EtChart.of W.ι)
    refine ⟨_, u, i, e, fun y v => ?_⟩
    rw [hr, hr']
    exact (v.germ_res i r).trans ((congrArg v.germ he).trans (v.germ_res i r').symm)
public abbrev EtO (X : Scheme.{0}) : RingSh (EtSite X) where
  stalk x := x.O
  sheets := EtOSheets X
  good_zero := ⟨0, fun _ t => (map_zero t.germ).symm⟩
  good_one := ⟨1, fun _ t => (map_one t.germ).symm⟩
  good_add := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩
    refine ⟨r + r', fun x t => ?_⟩
    rw [map_add, ← hr, ← hr']; rfl
  good_neg := by
    rintro U s ⟨r, hr⟩
    refine ⟨-r, fun x t => ?_⟩
    rw [map_neg, ← hr]; rfl
  good_mul := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩
    refine ⟨r * r', fun x t => ?_⟩
    rw [map_mul, ← hr, ← hr']; rfl
namespace EtO
public instance : (EtOSheets X).Additive :=
  (fun R : RingSh (EtSite X) => (inferInstance : R.sheets.Additive)) (EtO X)
public instance : (EtOSheets X).HasMul :=
  (fun R : RingSh (EtSite X) => (inferInstance : R.sheets.HasMul)) (EtO X)
public instance (M : ModSh (EtO X)) (x : X.GeomPt) : Module x.O (M x) := M.instModule x
public instance (M : ModSh (EtO X)) : (EtOSheets X).HasSMul M.sheets := ⟨fun _ _ _ => M.good_smul⟩
public instance : (EtOSheets X).HasSMul (EtOSheets X) := ⟨fun _ _ _ => (EtO X).good_mul⟩
variable {U V : X.EtChart}
lemma good_iff (s : (EtO X).Fam U) :
    (EtO X).Good s ↔ ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r := Iff.rfl
lemma germ_good (U : X.EtChart) (r : Γ(U.left, ⊤)) :
    (EtO X).Good (U := U) (fun _ t => t.germ r) := ⟨r, fun _ _ => rfl⟩
public def secEquiv (U : X.EtChart) : Γ(U.left, ⊤) ≃+* (EtO X).Sec U where
  toEquiv := Equiv.ofBijective (fun r => (EtO X).sheets.mkSec _ (germ_good U r))
    ⟨fun _ _ e => Lift.germ_ext U.hom fun x t => congrArg (fun s => s.app x t) e, fun s => by
      obtain ⟨r, hr⟩ := s.good
      exact ⟨r, Sheets.Hom.ext (funext fun x => funext fun t => (hr x t).symm)⟩⟩
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun t => map_add t.germ _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun t => map_mul t.germ _ _)
@[simp] lemma secEquiv_apply (U : X.EtChart) (r : Γ(U.left, ⊤))
    (x : X.GeomPt) (t : x.Lift U.hom) :
    secEquiv U r x t = t.germ r := rfl
lemma secEquiv_res (i : V ⟶ U) (r : Γ(U.left, ⊤)) :
    (EtO X).res i (secEquiv U r) = secEquiv V (i.left.appTop r) := by
  apply Sheets.Hom.ext; funext x t; exact t.germ_res i r
lemma global_germ (r : Γ(X, ⊤)) :
    (EtO X).sheets.Global (fun x => x.germ r) :=
  fun U => ⟨U.hom.appTop r, fun _ t => (t.germ_appTop r).symm⟩
lemma global_iff (s : (EtO X).Raw) :
    (EtO X).sheets.Global s ↔ ∃ r : Γ(X, ⊤), ∀ x, s x = x.germ r := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := hs (Scheme.EtChart.of (𝟙 X))
    let t (x : X.GeomPt) : x.Lift (𝟙 X) := ⟨x.hom, Category.comp_id _⟩
    exact ⟨r, fun x => (hr x (t x)).trans ((t x).germ_appTop r)⟩
  · rintro ⟨r, hr⟩
    exact (funext hr).symm ▸ global_germ r
public def globalEquiv (X : Scheme.{0}) : Γ(X, ⊤) ≃+* (EtO X).Sections where
  toEquiv := Equiv.ofBijective (fun r => (EtO X).sheets.mkGlobal _ (global_germ r))
    ⟨fun _ _ e => ext_germ fun x => congrArg (fun s => s.app x ()) e, fun s => by
      obtain ⟨r, hr⟩ := (global_iff _).mp s.isGlobal
      exact ⟨r, Sheets.Hom.ext (funext fun x => funext fun _ => (hr x).symm)⟩⟩
  map_add' _ _ := Sheets.Hom.ext (funext fun x => funext fun _ => map_add x.germ _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun x => funext fun _ => map_mul x.germ _ _)
@[simp] lemma globalEquiv_apply (r : Γ(X, ⊤)) (x : X.GeomPt) (u : Unit) :
    globalEquiv X r x u = x.germ r := rfl
public abbrev map (f : X ⟶ Y) : RingSh.Map (EtSite.map f) (EtO Y) (EtO X) where
  stalk x := x.mapO f
  good := by
    apply OverSite.from_pull
    intro U V i w s
    obtain ⟨r, rfl⟩ := (secEquiv V).surjective s
    exact ⟨i.appTop r, fun x t => t.germ_map w r⟩
lemma map_stalk (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.mapO f := rfl
lemma rawMap_apply (f : X ⟶ Y) (s : (EtO Y).Raw) (x : X.GeomPt) :
    (map f).rawMap s x = x.mapO f (s (x.push f)) := rfl
@[simp] lemma rawMap_id (s : (EtO X).Raw) : (map (𝟙 X)).rawMap s = s :=
  funext fun x => DFunLike.congr_fun x.mapO_id (s x)
lemma rawMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : (EtO Z).Raw) :
    (map (f ≫ g)).rawMap s = (map f).rawMap ((map g).rawMap s) :=
  funext fun x => DFunLike.congr_fun (x.mapO_comp f g) (s (x.push (f ≫ g)))
lemma sections_globalEquiv (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (map f).sections (globalEquiv Y r) = globalEquiv X (f.appTop r) := by
  apply Sheets.Hom.ext; funext x _
  exact x.germ_naturality f r
lemma sec_secEquiv {V : Y.EtChart} {f : X ⟶ Y} {i : U.left ⟶ V.left}
    (w : CommSq i U.hom V.hom f) (r : Γ(V.left, ⊤)) :
    (map f).sec (OverSite.square _ w) (secEquiv V r) = secEquiv U (i.appTop r) := by
  apply Sheets.Hom.ext; funext x t
  exact t.germ_map w r
end EtO
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace EtSite
public abbrev spMap (σ : R →+* S) := map (Sp.map σ)
variable {σ : R →+* S} [Algebra R A]
public def ev (x : (Sp S).GeomPt) (s : Sol σ A) : Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm
@[simp] theorem ev_apply (x : (Sp S).GeomPt) (s : Sol σ A) (a) :
    ev x s a = x.rv (s a) := rfl
local instance _mtInst_71 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
theorem triangle (s : Sol σ A) :
    Sp.map s.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map σ := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)
theorem of_triangle (g : Sp S ⟶ Sp A)
    (h : g ≫ Sp.map (algebraMap R A) = Sp.map σ) :
    ∃ s : Sol σ A, Sp.map s.toRingHom = g := by
  have e : (Sp.pre g).comp (algebraMap R A) = σ := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, h]
  have := DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g, this⟩, Sp.map_pre g⟩
theorem hom_ev (x : (Sp S).GeomPt) (s : Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = x.hom ≫ Sp.map s.toRingHom := by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp, map_rv]
variable [Algebra.Etale R A]
theorem ev_ext (s t : Sol σ A) (h : ∀ x, ev x s = ev x t) : s = t := by
  have hh : Sp.map s.toRingHom = Sp.map t.toRingHom := by
    refine OverPoint.hom_ext _ ((triangle s).trans (triangle t).symm) ?_
    intro x
    rw [push_eq_iff, ← hom_ev, ← hom_ev, h]
  have he := DFunLike.congr_fun (Function.LeftInverse.injective Sp.pre_map hh)
  exact Sol.ext he
theorem global_ev (s : Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s) := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_, triangle s, fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..
theorem of_global {u : ∀ x, Sol (spMap σ x).rv A}
    (h : ((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s : Sol σ A, ∀ x, ev x s = u x := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)) := by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g, hg, eq⟩ := (over_global_iff _).mp hu
  obtain ⟨s, rfl⟩ := of_triangle g hg
  exact ⟨s, fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩
variable [Algebra R B]
public def self (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Sol (algebraMap R B) B :=
  ⟨RingHom.id _, fun _ => rfl⟩
theorem sol_induction {motive : ∀ x : (Sp R).GeomPt, Sol x.rv B → Prop}
    (taut : ∀ y, motive _ (ev y (self R B))) (x : (Sp R).GeomPt) (u : Sol x.rv B) :
    motive x u := by
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact taut y
theorem hom_ext (f g : A →ₐ[R] B)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv B), u.comp f = u.comp g) : f = g :=
  Sol.equivAlgHom.symm.injective (ev_ext _ _ fun y => h _ (ev y (self R B)))
theorem of_map [Algebra.Etale R B] {f : ∀ x : (Sp R).GeomPt, Sol x.rv B → Sol x.rv A}
    (h : (sol R B).Map (sol R A) f) :
    ∃ g : A →ₐ[R] B, ∀ x u, u.comp g = f x u := by
  obtain ⟨s, hs⟩ := of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s, sol_induction hs⟩
omit [Algebra.Etale R A] in
public def evalSelf (x : (Sp R).GeomPt) : Sol x.rv R := ⟨x.rv, fun _ => rfl⟩
theorem global_evalSelf : (sol R R).Global evalSelf := by
  have hu (x : (Sp R).GeomPt) (u : Sol x.rv R) : u = evalSelf x := Sol.ext u.commutes
  intro U
  refine (sol R R).locality fun x t => ?_
  obtain ⟨_, _, _, e, s, hs, -⟩ := (sol R R).exists_good_over t (evalSelf x)
  exact ⟨_, _, _, e, hs.congr (fun y _ => hu y _)⟩
theorem global_sol {s : ∀ x : (Sp R).GeomPt, Sol x.rv A} :
    (sol R A).Global s ↔ ∃ f : A →ₐ[R] R, ∀ x, (evalSelf x).comp f = s x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := of_map (B := R) (f := fun x _ => s x) fun _ _ _ => h _
    exact ⟨f, fun x => hf x _⟩
  · rintro ⟨f, hf⟩
    rw [← funext hf]
    exact (map_sol_comp f).global global_evalSelf
end EtSite
namespace EtSite
variable [Algebra R A]
public def res [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) : Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)
@[simp]
theorem res_apply [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) (a) :
    res f x u a = u (f a) := rfl
theorem map_res [Algebra.Etale R A] [Algebra S B] [Algebra.Etale S B]
    {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A) :
    (sol S B).Map ((spMap σ).pullSheets (sol R A)) (res f) := by
  have w : CommSq (Sp.map f.toRingHom) (affine S B).hom (affine R A).hom (Sp.map σ) :=
    ⟨(triangle f).trans (Sp.map_comp ..)⟩
  rw [map_sol_iff]
  refine ((spMap σ).pull_good (OverSite.square_good w) affGood_sol).congr fun x t => ?_
  have := DFunLike.congr_fun (t.up.rv_push f.toRingHom)
  exact Sol.ext this
variable [Algebra R S]
public def tensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x : (Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)
@[simp] theorem tensor_apply (x : (Sp S).GeomPt) (u : Sol x.rv (S ⊗[R] A)) (a : A) :
    tensor R A x u a = u (1 ⊗ₜ a) := rfl
theorem map_tensor [Algebra.Etale R A] :
    (sol S (S ⊗[R] A)).Map ((spMap (algebraMap R S)).pullSheets (sol R A))
      (fun x => tensor R A x) := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  exact map_res ((Sol.equivAlgHom.symm f).ofEq (IsScalarTower.algebraMap_eq R S _))
end EtSite
namespace Geom
variable {S T : Site}
public def sendLoop (f : Geom S T) (x : S.pt) : S.FPath x x →* T.FPath (f x) (f x) where
  toFun := f.sendPath
  map_one' := f.sendPath_refl x
  map_mul' _ _ := f.sendPath_trans _ _
theorem continuous_sendLoop (f : Geom S T) (x : S.pt) : Continuous (f.sendLoop x) :=
  f.continuous_sendPath
end Geom
public abbrev EtPath {X : Scheme.{0}} (x y : X.GeomPt) := (EtSite X).FPath x y
namespace Site.FPath
open EtSite
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z : (EtSite (Sp R)).pt} {u v : (EtSite (Sp S)).pt} {σ : R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
public def trSol (g : EtPath x y) : Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol
theorem locallyConstant_trSol :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A)) :=
  locallyConstant_tr lisse_sol
@[simp] theorem trSol_refl : (.refl x : EtPath x x).trSol (A := A) = .refl _ :=
  tr_refl _ lisse_sol
@[simp]
theorem trSol_trans (g : EtPath x y) (k : EtPath y z) :
    (g.trans k).trSol (A := A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol
@[simp] theorem trSol_symm (g : EtPath x y) :
    g.symm.trSol (A := A) = g.trSol.symm :=
  tr_symm _ lisse_sol
theorem trSol_ev (g : EtPath u v) (s : Sol σ A) :
    ((spMap σ).sendPath g).trSol (ev u s) = ev v s := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_global _ (global_ev s)
theorem trSol_evalSelf (g : EtPath x y) :
    g.trSol (evalSelf x) = evalSelf y :=
  g.tr_global lisse_sol global_evalSelf
theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g : EtPath x y) (s : Sol x.rv A) (f : B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s
variable [ConnectedSpace (PrimeSpectrum S)]
theorem trSol_res [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    (g : EtPath u v) (s : Sol u.rv B) (f : Sol ((algebraMap S B).comp σ) A) :
    ((spMap σ).sendPath g).trSol (res f u s) = res f v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ (map_res f) s
theorem trSol_tensor [Algebra R S] (g : EtPath u v) (s : Sol u.rv (S ⊗[R] A)) :
    ((spMap (algebraMap R S)).sendPath g).trSol (tensor R A u s) =
      tensor R A v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ map_tensor s
end Site.FPath
namespace EtSite
open Site
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x : (EtSite (Sp R)).pt}
theorem sp_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected := by
  have : PreconnectedSpace (Sp R) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _
theorem path_nonempty (x y : (Sp R).GeomPt) : Nonempty (EtPath x y) :=
  FPath.nonempty (sp_preconnected _) x y
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem fixed (s : Sol x.rv A) (h : ∀ g : EtPath x x, g.trSol s = s) :
    ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s := by
  obtain ⟨t, ht, e⟩ := FPath.global_of_fixed (sp_preconnected _) lisse_sol s h
  obtain ⟨f, hf⟩ := global_sol.mp ht
  exact ⟨f, (hf x).trans e⟩
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
theorem full (f : Sol x.rv B → Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = f s := by
  obtain ⟨t, ht, rfl⟩ := FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m, hm⟩ := of_map ht
  exact ⟨m, hm x⟩
theorem faithful (f g : A →ₐ[R] B) (h : ∀ s : Sol x.rv B, s.comp f = s.comp g) :
    f = g := by
  have := FPath.map_unique (sp_preconnected _) lisse_sol lisse_sol
    (map_sol_comp f) (map_sol_comp g) (funext h)
  exact hom_ext _ _ (congr_fun₂ this)
theorem full_iso (e : Sol x.rv B ≃ Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (e s) = e (g.trSol s)) :
    ∃ m : A ≃ₐ[R] B, ∀ s, s.comp m.toAlgHom = e s := by
  obtain ⟨f, hf⟩ := full e h
  obtain ⟨g, hg⟩ := full e.symm fun k s =>
    e.injective (by rw [← h, e.apply_symm_apply, e.apply_symm_apply])
  have fg : f.comp g = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp f).comp g = s from by rw [hg, hf, e.symm_apply_apply]
  have gf : g.comp f = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp g).comp f = s from by rw [hf, hg, e.apply_symm_apply]
  exact ⟨.ofAlgHom f g fg gf, hf⟩
theorem mem_closure [Fact OAI.MT.M5] (H : Subgroup (EtPath x x)) (k : EtPath x x)
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) → k.trSol s = s) :
    k ∈ closure (H : Set (EtPath x x)) := by
  apply FPath.mem_closure_of_fixed (sp_preconnected _)
  intro M a ha v hv
  obtain ⟨A, _, _, _, _, e, he⟩ := (Fact.out (p := OAI.MT.M5)) ha
  have eq (g : EtPath x x) : g.trSol (e x v) = e x (g.tr ha v) :=
    g.tr_map ha lisse_sol he v
  apply (e x).injective
  rw [← eq]
  exact h _ _ fun g hg => by rw [eq, hv g hg]
theorem dense [Fact OAI.MT.M5] (H : Subgroup (EtPath x x))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) →
        ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s) :
    Dense (H : Set (EtPath x x)) := fun k => mem_closure H k fun A _ _ _ _ s hs => by
  obtain ⟨f, rfl⟩ := h A s hs
  rw [k.trSol_comp, k.trSol_evalSelf]
variable [ConnectedSpace (PrimeSpectrum S)]
theorem pull_fixed {σ : R →+* S} (y : (Sp S).GeomPt)
    (s : Sol (spMap σ y).rv A)
    (h : ∀ g : EtPath y y, ((spMap σ).sendPath g).trSol s = s) :
    ∃ t, ev y t = s := by
  simp only [FPath.trSol, Geom.sendPath_tr] at h
  obtain ⟨r, hr, rfl⟩ := FPath.global_of_fixed (sp_preconnected _) (lisse_sol.pull _) s h
  obtain ⟨t, ht⟩ := of_global hr
  exact ⟨t, ht y⟩
variable [Algebra R S]
end EtSite
namespace EtSite
open scoped Classical
open Site
variable [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem invariant_idem (P : Sol x.rv A → Prop)
    (h : ∀ (g : EtPath x x) s, P (g.trSol s) ↔ P s) :
    ∃ a : A, IsIdempotentElem a ∧
      ∀ y (g : EtPath x y) s, g.trSol s a = if P s then 1 else 0 := by
  obtain ⟨f, hf, eq⟩ := FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu : (Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_ : Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a, idem, ea⟩ := hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a, idem, fun y g s => ?_⟩
  have e := g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const, eq, Equiv.refl_apply] at e
  rw [ea, FPath.trSol, ← e]
  simp
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
open Algebra.TensorProduct (includeLeft includeRight)
theorem transfer_idem {I : Type*} [Fintype I] (b : Module.Basis I R A)
    (P : Sol x.rv A → Sol x.rv B → Prop)
    (h : ∀ (g : EtPath x x) s t, P (g.trSol s) (g.trSol t) ↔ P s t) :
    ∃ c : I → B, IsIdempotentElem (∑ i, c i ⊗ₜ[R] b i) ∧
      ∀ y (g : EtPath x y) s t,
        ∑ i, g.trSol t (c i) * g.trSol s (b i) = if P s t then 1 else 0 := by
  have : Algebra.Etale R (B ⊗[R] A) := .comp _ B _
  have : Module.Finite R (B ⊗[R] A) := .trans B _
  obtain ⟨J, hJ, e⟩ := invariant_idem (fun z : Sol x.rv (B ⊗[R] A) =>
    P (z.comp includeRight) (z.comp includeLeft)) (fun g z => by
      rw [← g.trSol_comp, ← g.trSol_comp]; exact h ..)
  let c := fun i => (b.baseChange B).repr J i
  have Jc : ∑ i, c i ⊗ₜ[R] b i = J := by
    simpa [c, smul_tmul'] using (b.baseChange B).sum_repr J
  refine ⟨c, by rw [Jc]; exact hJ, fun y g s t => ?_⟩
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair t s
  rw [← e y g z, g.trSol_comp, g.trSol_comp, ← Jc]
  simp [← map_mul]
end EtSite
public structure EtRoot (R : Type) [CommRing R] where
  n : ℕ
  ne : n ≠ 0
  t : R
  t_unit : IsUnit t
  n_unit : IsUnit (n : R)
theorem _root_.OAI.NumberTheory.Transcendence.EtRoot.ext : ∀ {R : Type} {inst : CommRing.{0} R} {x y : OAI.NumberTheory.Transcendence.EtRoot R}, Eq.{1} x.n y.n → Eq.{1} x.t y.t → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.EtRoot.ext_iff : ∀ {R : Type} {inst : CommRing.{0} R} {x y : OAI.NumberTheory.Transcendence.EtRoot R}, Eq.{1} x y ↔ Eq.{1} x.n y.n ∧ Eq.{1} x.t y.t := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.EtRoot.ext _h0 _h1⟩
namespace EtRoot
open Polynomial EtSite
theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (h : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, mul_comm, mul_comm f,
    add_comm, e]⟩
  have : IsLocalization.Away (1 : AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
    rw [show P.g = 1 from rfl, map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm
variable (P : EtRoot R)
public def poly : R[X] := X ^ P.n - C P.t
theorem monic : P.poly.Monic := monic_X_pow_sub_C _ P.ne
theorem separable : P.poly.Separable := separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit
public abbrev Alg := AdjoinRoot P.poly
public instance : Algebra.Etale R P.Alg := etale_adjoinRoot _ P.monic P.separable
public instance : Module.Finite R P.Alg := Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis
public def root : P.Alg := AdjoinRoot.root P.poly
theorem root_pow : P.root ^ P.n = algebraMap R P.Alg P.t := by
  have h : eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0 := AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h
public def lift (σ : R →+* S) (a : S) (h : a ^ P.n = σ P.t) : Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly, h]), fun _ => AdjoinRoot.lift_of ..⟩
@[simp] theorem lift_root (σ : R →+* S) (a : S) (h) : P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h := by simp [poly, h]) ..
public def equiv (σ : R →+* S) : Sol σ P.Alg ≃ {z : S // z ^ P.n = σ P.t} where
  toFun s := ⟨s P.root, by rw [← map_pow, root_pow, Sol.commutes]⟩
  invFun z := P.lift σ z z.property
  left_inv s := by
    let u := P.lift σ (s P.root) (by rw [← map_pow, root_pow, Sol.commutes])
    have : u.toRingHom = s.toRingHom :=
      AdjoinRoot.ringHom_ext (RingHom.ext fun r => (u.commutes r).trans (s.commutes r).symm)
        (P.lift_root ..)
    have := DFunLike.congr_fun this
    exact Sol.ext this
  right_inv z := Subtype.ext (P.lift_root ..)
public abbrev Roots (x : (EtSite (Sp R)).pt) := {z : x.Ω // z ^ P.n = x.rv P.t}
public def base (σ : R →+* S) : EtRoot S :=
  ⟨P.n, P.ne, σ P.t, P.t_unit.map σ, by rw [← map_natCast σ]; exact P.n_unit.map σ⟩
variable [ConnectedSpace (PrimeSpectrum R)] {x y z : (EtSite (Sp R)).pt}
public def tr (g : EtPath x y) : P.Roots x ≃ P.Roots y :=
  (P.equiv _).symm.trans (g.trSol.trans (P.equiv _))
@[simp] theorem tr_refl : P.tr (.refl x) = .refl _ := by ext; simp [tr]
@[simp] theorem tr_trans (g : EtPath x y) (k : EtPath y z) :
    P.tr (g.trans k) = (P.tr g).trans (P.tr k) := by ext; simp [tr]
theorem locallyConstant_tr : IsLocallyConstant (P.tr (x := x) (y := y)) :=
  Site.FPath.locallyConstant_trSol.comp (fun e => (P.equiv _).symm.trans (e.trans (P.equiv _)))
public def Moves (g : EtPath x y) (u : x.Ω) (v : y.Ω) : Prop :=
  ∃ s : Sol x.rv P.Alg, u = s P.root ∧ v = g.trSol s P.root
theorem moves_tr (g : EtPath x y) (u : P.Roots x) :
    P.Moves g u (P.tr g u) :=
  ⟨(P.equiv _).symm u, (P.lift_root _ _ u.2).symm, rfl⟩
variable {P} {g : EtPath x y} {u : x.Ω} {v : y.Ω}
theorem Moves.unique (h : P.Moves g u v) {v'} (h' : P.Moves g u v') : v = v' := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨s', e, rfl⟩ := h'
  obtain rfl : s = s' := (P.equiv _).injective (Subtype.ext e)
  rfl
theorem Moves.eq_tr (h : P.Moves g u v) {t : P.Roots x} (ht : t.val = u) :
    v = (P.tr g t).val :=
  h.unique (ht ▸ P.moves_tr g t)
theorem moves_of_sol (P : EtRoot R) (g : EtPath x y)
    [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : Sol x.rv A) (a : A) (h : a ^ P.n = algebraMap R A P.t) :
    P.Moves g (s a) (g.trSol s a) := by
  let f := Sol.equivAlgHom (P.lift _ a h)
  have e : f P.root = a := P.lift_root _ _ h
  exact ⟨s.comp f, by rw [Sol.comp_apply, e], by rw [g.trSol_comp, Sol.comp_apply, e]⟩
theorem Moves.pow (h : P.Moves g u v) (Q : EtRoot R) (k : ℕ)
    (hn : P.n = Q.n * k) (ht : P.t = Q.t) :
    Q.Moves g (u^k) (v^k) := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [← map_pow, ← map_pow]
  exact Q.moves_of_sol g s _ (by rw [← pow_mul', ← hn, root_pow, ht])
theorem Moves.mul {Q : EtRoot R} (h : P.Moves g u v) {u' v'} (h' : Q.Moves g u' v')
    (L : EtRoot R) (hn : P.n = L.n) (hn' : Q.n = L.n) (ht : P.t * Q.t = L.t) :
    L.Moves g (u * u') (v * v') := by
  have : Algebra.Etale R (P.Alg ⊗[R] Q.Alg) := .comp _ P.Alg _
  have : Module.Finite R (P.Alg ⊗[R] Q.Alg) := .trans P.Alg _
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair s t
  rw [g.trSol_comp, g.trSol_comp, Sol.comp_apply, Sol.comp_apply, Sol.comp_apply,
    Sol.comp_apply, ← map_mul, ← map_mul]
  exact L.moves_of_sol g z _ (by
    rw [mul_pow, ← map_pow, ← map_pow, ← hn, P.root_pow, hn, ← hn', Q.root_pow,
      AlgHom.commutes, AlgHom.commutes, ← map_mul, ht])
theorem Moves.eq_refl {u v : x.Ω} (h : P.Moves (.refl x) u v) : u = v := by
  obtain ⟨s, rfl, rfl⟩ := h
  simp
variable (P) {x' y' : (EtSite (Sp S)).pt}
theorem moves_ev (σ : R →+* S) (g : EtPath x' y') (a : S) (h : a ^ P.n = σ P.t) :
    P.Moves ((spMap σ).sendPath g) (x'.rv a) (y'.rv a) :=
  ⟨ev x' (P.lift _ a h), by rw [ev_apply, lift_root], by rw [g.trSol_ev, ev_apply, lift_root]⟩
theorem moves_base [ConnectedSpace (PrimeSpectrum S)] (σ : R →+* S) (g : EtPath x' y')
    {u v} (h : (P.base σ).Moves g u v) :
    P.Moves ((spMap σ).sendPath g) u v := by
  let Q := P.base σ
  let f := P.lift ((algebraMap S Q.Alg).comp σ) Q.root Q.root_pow
  have e : f P.root = Q.root := P.lift_root _ _ Q.root_pow
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨res f _ s, by rw [res_apply, e], by rw [g.trSol_res, res_apply, e]⟩
end EtRoot
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Cover ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
variable {k : Type} [Field k]
variable (k) in
theorem exists_root_cover [CharZero k] (n : ℕ) [NeZero n] :
    ∃ (A : Cover (line k)) (r : A), r ^ n = A.t ∧
      ∃ q : Sol (RingHom.id k) A, q r = 1 := by
  have hn : IsUnit (n : R k) := by
    rw [← map_natCast (algebraMap k (R k))]
    exact (NeZero.ne (n : k)).isUnit.map _
  let p : EtRoot (R k) := ⟨n, NeZero.ne _, t k, isUnit_t k, hn⟩
  let A := Cover.ofRing (line k) p.Alg
  refine ⟨A, p.root, p.root_pow, ?_⟩
  have hu : (1 : k) ^ p.n = (base k).toRingHom p.t := by simp [p]
  let q := p.lift (base k).toRingHom 1 hu
  refine ⟨⟨q.toRingHom, ?_⟩, p.lift_root _ _ hu⟩
  intro a
  rw [IsScalarTower.algebraMap_apply k (R k) A]
  exact (q.commutes _).trans ((base k).commutes a)
open Complex
theorem root_transport [CurveTopo] {ι : k →+* ℂ} {x y : Sol ι (R k)}
    (γ : Path x y) (n : ℕ) [NeZero n] (f : unitInterval → ℂ)
    (hc : Continuous f) (hf : ∀ s, f s ^ n = γ s (t k)) :
    f 1 = f 0 * exp (regularWord (.mk γ) [ω k] / n) := by
  have h (s) : f s ≠ 0 := by
    intro e
    exact val_ne_zero _ ((hf s).symm.trans (by rw [e, zero_pow (NeZero.ne n)]))
  obtain ⟨g,hg,-⟩ := isCoveringMap_exp.exists_path_lifts
    ⟨_, hc.subtype_mk h⟩ (log (f 0)) (Subtype.ext (exp_log (h 0)).symm)
  have e (s) : exp (g s) = f s := congrArg Subtype.val (congrFun hg s)
  have L := single_pole_log _ () (γ.map (poleEquiv (puncture k) ι).continuous)
    (fun s => n * g s) (by fun_prop) (by
      intro s
      rw [exp_sub, exp_nat_mul, exp_nat_mul, e, e, hf, hf]
      simp [poleEquiv_apply])
  have w : regularWord (.mk γ) [ω k] = n * g 1 - n * g 0 := by
    rw [regularWord_ω]
    exact L
  rw [w, ← mul_sub, mul_div_cancel_left₀ _ (NeZero.ne _), exp_sub, e, e,
    mul_div_cancel₀ _ (h _)]
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.ProPath ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Path.Homotopic.Quotient Function Topology
open ProfiniteGrp.ProfiniteCompletion (completion)
universe u
variable {X : Type u} [TopologicalSpace X] {w x y z : X}
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
namespace ProPath
public abbrev LoopCompletion (x : X) : Type u :=
  completion (GrpCat.of (FundamentalGroup X x))
public def eta (x : X) : FundamentalGroup X x →* LoopCompletion x :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (FundamentalGroup X x))).hom
theorem denseRange_eta (x : X) : DenseRange (eta x) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange _
public def lift (f : FundamentalGroup X x →* G) : LoopCompletion x →ₜ* G :=
  (ProfiniteGrp.ProfiniteCompletion.lift
    (P := ProfiniteGrp.of G) (GrpCat.ofHom f)).hom
@[simp]
theorem lift_eta (f : FundamentalGroup X x →* G) (p : FundamentalGroup X x) :
    lift f (eta x p) = f p :=
  CategoryTheory.ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := ProfiniteGrp.of G)
      (GrpCat.ofHom f)) p
open scoped Classical in
public def route (h : Joined x y) : πpath x y :=
  if e : y = x then (refl x).cast rfl e else .mk h.somePath
@[simp] theorem route_self (x : X) : route (Joined.refl x) = refl x := by
  simp [route]
end ProPath
public structure ProPath (x y : X) where
  joined : Joined x y
  loop : ProPath.LoopCompletion x
namespace ProPath
theorem loop_injective : Injective (loop : ProPath x y → _) := by
  rintro ⟨⟩ ⟨⟩
  simp
public instance : TopologicalSpace (ProPath x y) :=
  .induced loop inferInstance
theorem isEmbedding_loop : IsEmbedding (loop : ProPath x y → _) :=
  ⟨⟨rfl⟩, loop_injective⟩
theorem continuous_loop : Continuous (loop : ProPath x y → _) :=
  isEmbedding_loop.continuous
public instance : T2Space (ProPath x y) :=
  isEmbedding_loop.t2Space
theorem continuous_mk (h : Joined x y) : Continuous (ProPath.mk h) :=
  isEmbedding_loop.continuous_iff.mpr continuous_id
theorem mk_surjective (h : Joined x y) : Surjective (ProPath.mk h) :=
  fun p => ⟨p.loop, rfl⟩
public instance : CompactSpace (ProPath x y) := by
  rcases isEmpty_or_nonempty (ProPath x y) with h|⟨⟨p⟩⟩
  · infer_instance
  exact (mk_surjective p.joined).compactSpace (continuous_mk _)
public instance : TotallyDisconnectedSpace (ProPath x y) where
  isTotallyDisconnected_univ _ _ hs _ ha _ hb :=
    loop_injective ((hs.image _ continuous_loop.continuousOn).subsingleton
      (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))
theorem joined_path (p : πpath x y) : Joined x y := ⟨p.out⟩
public def of (p : πpath x y) : ProPath x y :=
  ⟨joined_path p, eta x (p.trans (route (joined_path p)).symm)⟩
theorem loop_of (p : πpath x y) :
    (of p).loop = eta x (p.trans (route (joined_path p)).symm) := rfl
@[simp] theorem loop_of_loop (p : πpath x x) : (of p).loop = eta x p := by
  simp [loop_of]
theorem denseRange_of : DenseRange (of : πpath x y → _) := by
  intro p
  have hd := (mk_surjective p.joined).denseRange.comp (denseRange_eta x) (continuous_mk _)
  refine closure_mono ?_ (hd p)
  rintro _ ⟨l,rfl⟩
  refine ⟨(show πpath x x from l).trans (route p.joined), loop_injective ?_⟩
  rw [loop_of]
  simp
theorem induction {motive : ProPath x y → Prop}
    (closed : IsClosed {p | motive p})
    (of : ∀ p : πpath x y, motive (ProPath.of p))
    (p : ProPath x y) : motive p :=
  denseRange_of.induction_on p closed of
theorem induction₂ {motive : ProPath w x → ProPath y z → Prop}
    (closed : IsClosed {p : _ × _ | motive p.1 p.2})
    (of : ∀ p q, motive (ProPath.of p) (ProPath.of q))
    (p : ProPath w x) (q : ProPath y z) : motive p q :=
  (denseRange_of.prodMap denseRange_of).induction_on (p := fun r => motive r.1 r.2)
    (p,q) closed (fun r => of r.1 r.2)
public def cast (p : ProPath w x) (h : y = w) (k : z = x) : ProPath y z :=
  h ▸ k ▸ p
@[simp] theorem cast_rfl (p : ProPath x y) : p.cast rfl rfl = p := rfl
@[simp] theorem cast_cast (p : ProPath w x) {a b : X}
    (h : y = w) (k : z = x) (i : a = y) (j : b = z) :
    (p.cast h k).cast i j = p.cast (i.trans h) (j.trans k) := by subst_vars; rfl
@[simp] theorem of_cast (p : πpath w x) (h : y = w) (k : z = x) :
    of (p.cast h k) = (of p).cast h k := by subst_vars; simp
theorem continuous_cast (h : y = w) (k : z = x) :
    Continuous (fun p : ProPath w x => p.cast h k) := by
  subst_vars
  exact continuous_id
public def refl (x : X) : ProPath x x := of (.refl x)
@[simp] theorem of_refl (x : X) : of (.refl x) = refl x := rfl
@[simp] theorem cast_refl (h : y = x) : (refl x).cast h h = refl y :=
  by subst_vars; rfl
public def conjBase (p : πpath x y) :
    LoopCompletion y →ₜ* LoopCompletion x :=
  lift
    { toFun := fun q => eta x (p.trans ((show πpath y y from q).trans p.symm))
      map_one' := by
        rw [FundamentalGroup.one_def, refl_trans, trans_symm]
        exact map_one _
      map_mul' := by
        intro a b
        rw [← map_mul, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
        simp }
theorem conjBase_eta (p : πpath x y) (q : πpath y y) :
    conjBase p (eta y q) = eta x (p.trans (q.trans p.symm)) :=
  lift_eta _ _
public def trans (p : ProPath x y) (q : ProPath y z) : ProPath x z :=
  ⟨p.joined.trans q.joined,
    (of ((route p.joined).trans (route q.joined))).loop *
      conjBase (route p.joined) q.loop * p.loop⟩
@[simp] theorem of_trans (p : πpath x y) (q : πpath y z) :
    of (p.trans q) = (of p).trans (of q) := by
  apply loop_injective
  simp only [trans, loop_of, conjBase_eta]
  rw [← map_mul, ← map_mul, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  simp
theorem continuous_trans : Continuous
    (fun p : ProPath x y × ProPath y z => p.1.trans p.2) := by
  rcases isEmpty_or_nonempty (ProPath x y × ProPath y z) with h|⟨⟨p⟩⟩
  · exact continuous_of_discreteTopology
  refine (continuous_mk (p.1.joined.trans p.2.joined)).comp
    (((continuous_const (y := (of ((route p.1.joined).trans (route p.2.joined))).loop)).mul
      ((conjBase (route p.1.joined)).continuous.comp
      (continuous_loop.comp continuous_snd))).mul (continuous_loop.comp continuous_fst))
theorem continuous_trans_comp {α : Type*} [TopologicalSpace α] {a b c : X}
    {f : α → ProPath a b} {g : α → ProPath b c} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => (f t).trans (g t)) :=
  @Continuous.comp' α (ProPath a b × ProPath b c) (ProPath a c) _ _ _ (fun t => (f t, g t)) (fun p => p.1.trans p.2)
    continuous_trans (hf.prodMk hg)
theorem cast_trans (p : ProPath x y) (q : ProPath y z)
    {a b c : X} (h : a = x) (i : b = y) (j : c = z) :
    (p.trans q).cast h j = (p.cast h i).trans (q.cast i j) := by subst_vars; rfl
@[simp] theorem trans_cast_cast (p : ProPath x y) (q : ProPath y z)
    {a b c : X} (h : a = x) (i : b = y) (j : c = z) :
    (p.cast h i).trans (q.cast i j) = (p.trans q).cast h j := by subst_vars; rfl
@[simp] theorem refl_trans (p : ProPath x y) : (refl x).trans p = p := by
  induction p using induction
  · exact isClosed_eq (continuous_trans_comp continuous_const continuous_id) continuous_id
  · simp only [← of_refl, ← of_trans, Path.Homotopic.Quotient.refl_trans]
@[simp] theorem trans_refl (p : ProPath x y) : p.trans (refl y) = p := by
  induction p using induction
  · exact isClosed_eq (continuous_trans_comp continuous_id continuous_const) continuous_id
  · simp only [← of_refl, ← of_trans, Path.Homotopic.Quotient.trans_refl]
@[simp] theorem trans_assoc (p : ProPath w x) (q : ProPath x y) (r : ProPath y z) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction p using induction
  · exact isClosed_eq (continuous_trans_comp (continuous_trans_comp continuous_id continuous_const) continuous_const) (continuous_trans_comp continuous_id continuous_const)
  induction q, r using induction₂
  · exact isClosed_eq (continuous_trans_comp (continuous_trans_comp continuous_const continuous_fst) continuous_snd) (continuous_trans_comp continuous_const continuous_trans)
  simp only [← of_trans, Path.Homotopic.Quotient.trans_assoc]
public def symm (p : ProPath x y) : ProPath y x :=
  ⟨p.joined.symm,
   (of (route p.joined).symm).loop * conjBase (route p.joined).symm p.loop⁻¹⟩
@[simp] theorem of_symm (p : πpath x y) : of p.symm = (of p).symm := by
  apply loop_injective
  simp only [symm, loop_of]
  rw [← map_inv, FundamentalGroup.inv_def, conjBase_eta,
      ← map_mul, FundamentalGroup.mul_def]
  simp
theorem continuous_symm : Continuous (symm : ProPath x y → _) := by
  rcases isEmpty_or_nonempty (ProPath x y) with h|⟨⟨p⟩⟩
  · exact continuous_of_discreteTopology
  let u := (route p.joined).symm
  exact (continuous_mk p.joined.symm).comp
    ((continuous_const (y := (of u).loop)).mul
      ((conjBase u).continuous.comp continuous_loop.inv))
theorem continuous_symm_comp {α : Type*} [TopologicalSpace α] {a b : X}
    {f : α → ProPath a b} (hf : Continuous f) :
    Continuous (fun t => (f t).symm) :=
  @Continuous.comp' α (ProPath a b) (ProPath b a) _ _ _ f symm continuous_symm hf
@[simp] theorem symm_refl (x : X) : (refl x).symm = refl x := by
  rw [← of_refl, ← of_symm, πpath.symm_refl]
@[simp] theorem symm_symm (p : ProPath x y) : p.symm.symm = p := by
  induction p using induction
  · exact isClosed_eq (continuous_symm_comp continuous_symm) continuous_id
  · rw [← of_symm, ← of_symm, πpath.symm_symm]
@[simp] theorem trans_symm (p : ProPath x y) : p.trans p.symm = refl x := by
  induction p using induction
  · exact isClosed_eq (continuous_trans_comp continuous_id continuous_symm) continuous_const
  · rw [← of_symm, ← of_trans, Path.Homotopic.Quotient.trans_symm, of_refl]
@[simp] theorem symm_trans (p : ProPath x y) : p.symm.trans p = refl y := by
  simpa only [symm_symm] using trans_symm p.symm
@[simp] theorem trans_symm_trans (p : ProPath x y) (q : ProPath x z) :
    p.trans (p.symm.trans q) = q := by rw [← trans_assoc, trans_symm, refl_trans]
@[simp] theorem symm_trans_trans (p : ProPath x y) (q : ProPath y z) :
    p.symm.trans (p.trans q) = q := by rw [← trans_assoc, symm_trans, refl_trans]
@[simp] theorem trans_left_cancel_iff (p : ProPath x y) (q r : ProPath y z) :
    p.trans q = p.trans r ↔ q = r := by
  constructor
  · intro h; simpa using congrArg p.symm.trans h
  · exact congrArg _
@[simp] theorem trans_right_cancel_iff (p q : ProPath x y) (r : ProPath y z) :
    p.trans r = q.trans r ↔ p = q := by
  constructor
  · intro h; simpa using congrArg (·.trans r.symm) h
  · rintro rfl; rfl
@[simp] theorem symm_of_trans (p : ProPath x y) (q : ProPath y z) :
    (p.trans q).symm = q.symm.trans p.symm :=
  (trans_left_cancel_iff (p.trans q) ..).mp (by rw [trans_symm]; simp)
@[simp] theorem symm_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    (p.cast h k).symm = p.symm.cast k h := by subst_vars; rfl
public instance : Group (ProPath x x) where
  mul p q := q.trans p
  mul_assoc p q r := (r.trans_assoc q p).symm
  one := refl x
  one_mul := trans_refl
  mul_one := refl_trans
  inv := symm
  inv_mul_cancel := trans_symm
theorem one_def : (1 : ProPath x x) = refl x := rfl
theorem mul_def (p q : ProPath x x) : p * q = q.trans p := rfl
theorem inv_def (p : ProPath x x) : p⁻¹ = p.symm := rfl
public instance : IsTopologicalGroup (ProPath x x) where
  continuous_mul := continuous_trans_comp continuous_snd continuous_fst
  continuous_inv := continuous_symm
public def ofLoop (x : X) : FundamentalGroup X x →* ProPath x x where
  toFun := of
  map_one' := rfl
  map_mul' p q := of_trans q p
public def loopEquiv (x : X) : ProPath x x ≃ₜ* LoopCompletion x where
  toFun := loop
  invFun := mk (Joined.refl x)
  continuous_toFun := continuous_loop
  continuous_invFun := continuous_mk (Joined.refl x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    induction p,q using induction₂
    · exact isClosed_eq (continuous_loop.comp continuous_mul) ((continuous_loop.comp continuous_fst).mul (continuous_loop.comp continuous_snd))
    · rw [mul_def, ← of_trans, loop_of_loop, loop_of_loop, loop_of_loop]
      exact map_mul _ _ _
@[simp] theorem loopEquiv_of (p : πpath x x) :
    loopEquiv x (of p) = eta x p := loop_of_loop p
public def extendHom (f : FundamentalGroup X x →* G) : ProPath x x →ₜ* G :=
  (lift f).comp (loopEquiv x)
@[simp] theorem extendHom_of (f : FundamentalGroup X x →* G) (p : πpath x x) :
    extendHom f (of p) = f p := by
  change lift f (loopEquiv x (of p)) = _
  rw [loopEquiv_of, lift_eta]
public def transHomeomorph (x : X) (q : ProPath y z) :
    ProPath x y ≃ₜ ProPath x z where
  toFun p := p.trans q
  invFun p := p.trans q.symm
  continuous_toFun := continuous_trans_comp continuous_id continuous_const
  continuous_invFun := continuous_trans_comp continuous_id continuous_const
  left_inv _ := by simp
  right_inv _ := by simp
@[simp] theorem transHomeomorph_apply (q : ProPath y z) (p : ProPath x y) :
    transHomeomorph x q p = p.trans q := rfl
section
variable {D : Type*} [TopologicalSpace D]
public def Extendable (f : πpath x y → D) : Prop :=
  ∃ g : ProPath x y → D, Continuous g ∧ ∀ p, g (of p) = f p
public def Extendable.extension {f : πpath x y → D} (h : Extendable f) :
    ProPath x y → D := h.choose
theorem Extendable.continuous_extension {f : πpath x y → D} (h : Extendable f) :
    Continuous h.extension := h.choose_spec.1
@[simp] theorem Extendable.extension_of {f : πpath x y → D} (h : Extendable f)
    (p : πpath x y) :
    h.extension (of p) = f p := h.choose_spec.2 p
theorem extendable_of_hom {f : πpath x y → D} (ρ : FundamentalGroup X x →* G)
    (g : πpath x y → G → D)
    (hg : ∀ p, Continuous (g p))
    (h : ∀ (l : πpath x x) (p : πpath x y), g p (ρ l) = f (l.trans p)) :
    Extendable f := by
  rcases isEmpty_or_nonempty (ProPath x y) with he|⟨⟨r⟩⟩
  · exact ⟨isEmptyElim, continuous_of_discreteTopology, fun p => isEmptyElim (of p)⟩
  let p := route r.joined
  refine ⟨fun q => g p (lift ρ q.loop), (hg p).comp ((lift ρ).continuous.comp continuous_loop),
    fun q => ?_⟩
  simp [loop_of, h, p]
end
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
theorem extendable_map (f : C(X,Y)) :
    Extendable (fun p : πpath x y => of (p.map f)) := by
  refine extendable_of_hom ((ofLoop (f x)).comp (FundamentalGroup.map f x))
    (fun p q => q.trans (of (p.map f))) (fun p => continuous_trans_comp continuous_id continuous_const) ?_
  intro l p
  rw [πpath.map_trans, of_trans]
  rfl
public def map (f : C(X,Y)) : ProPath x y → ProPath (f x) (f y) :=
  (extendable_map f).extension
theorem continuous_map (f : C(X,Y)) :
    Continuous (map f : ProPath x y → _) :=
  (extendable_map f).continuous_extension
@[simp] theorem map_of (f : C(X,Y)) (p : πpath x y) :
    (of p).map f = of (p.map f) :=
  (extendable_map f).extension_of _
@[simp] theorem map_refl (f : C(X,Y)) (x : X) :
    (refl x).map f = refl (f x) := map_of f (.refl x)
@[simp] theorem map_trans (f : C(X,Y)) (p : ProPath x y) (q : ProPath y z) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p, q using induction₂
  · exact isClosed_eq ((continuous_map f).comp continuous_trans) (continuous_trans_comp ((continuous_map f).comp continuous_fst) ((continuous_map f).comp continuous_snd))
  · simp only [← of_trans, map_of, πpath.map_trans]
@[simp] theorem map_symm (f : C(X,Y)) (p : ProPath x y) :
    p.symm.map f = (p.map f).symm := by
  induction p using induction
  · exact isClosed_eq ((continuous_map f).comp continuous_symm) (continuous_symm_comp (continuous_map f))
  · simp only [← of_symm, map_of, πpath.map_symm]
@[simp] theorem map_cast (f : C(X,Y)) (p : ProPath w x) (h : y = w) (k : z = x) :
    (p.cast h k).map f = (p.map f).cast (congrArg f h) (congrArg f k) := by subst_vars; rfl
theorem map_comp (p : ProPath x y) (f : C(X,Y)) (g : C(Y,Z)) :
    p.map (g.comp f) = (p.map f).map g := by
  induction p using induction
  · exact isClosed_eq (continuous_map (g.comp f)) ((continuous_map g).comp (continuous_map f))
  · rw [map_of, map_of, map_of, Path.Homotopic.Quotient.map_comp]
@[simp] theorem map_id (p : ProPath x y) : p.map (.id X) = p := by
  induction p using induction
  · exact isClosed_eq (g := fun p : ProPath x y => p) (continuous_map (.id X)) continuous_id
  · simp
theorem map_congr (p : ProPath x y) {f g : C(X,Y)} (h : ∀ a, f a = g a) :
    p.map f = (p.map g).cast (h x) (h y) := by
  have := ContinuousMap.ext h
  subst f
  rfl
theorem map_surjective (f : C(X,Y))
    (h : Surjective (fun p : πpath x y => p.map f)) :
    Surjective (map f : ProPath x y → _) := by
  intro q
  change q ∈ Set.range _
  induction q using induction with
  | closed => exact (isCompact_range (continuous_map f)).isClosed
  | of q => obtain ⟨p,rfl⟩ := h q; exact ⟨of p, map_of ..⟩
theorem map_leftInverse {f : C(X,Y)} {g : C(Y,X)} (h : LeftInverse g f) (p : ProPath x y) :
    (p.map f).map g = p.cast (h x) (h y) :=
  (map_comp p f g).symm.trans
    ((map_congr p (f := g.comp f) (g := .id X) h).trans (congrArg (fun q : ProPath x y =>
      q.cast (h x) (h y)) (map_id p)))
public def congr (e : X ≃ₜ Y) (x y : X) : ProPath x y ≃ₜ ProPath (e x) (e y) where
  toFun := map (e : C(X,Y))
  invFun q := (q.map (e.symm : C(Y,X))).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
  continuous_toFun := continuous_map (e : C(X,Y))
  continuous_invFun := @Continuous.comp' _ _ _ _ _ _ (map (e.symm : C(Y,X))) (fun p => p.cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm) (continuous_cast _ _) (continuous_map (e.symm : C(Y,X)))
  left_inv p := by
    dsimp only
    erw [map_leftInverse (f := (e : C(X,Y))) (g := (e.symm : C(Y,X))) e.left_inv,
      cast_cast, cast_rfl]
  right_inv q := by
    erw [map_cast,
      map_leftInverse (f := (e.symm : C(Y,X))) (g := (e : C(X,Y))) e.right_inv,
      cast_cast, cast_rfl]
@[simp] theorem congr_apply (e : X ≃ₜ Y) (p : ProPath x y) :
    congr e x y p = p.map (e : C(X,Y)) := rfl
end ProPath
public structure PathAction {X : Type*} [TopologicalSpace X] (F : X → Type*) where
  act {x y : X} : πpath x y → F x ≃ F y
  act_trans {x y z : X} (p : πpath x y) (q : πpath y z) (a : F x) :
    act (p.trans q) a = act q (act p a)
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ext.{_w0,_w1} : ∀ {X : Type _w0} {inst : TopologicalSpace.{_w0} X} {F : X → Type _w1} {x y : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F}, Eq.{max (_w0 + 1) (_w1 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} X inst F x) (@OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} X inst F y) → Eq.{max (_w0 + 1) (_w1 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ext_iff.{_w0,_w1} : ∀ {X : Type _w0} {inst : TopologicalSpace.{_w0} X} {F : X → Type _w1} {x y : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F}, Eq.{max (_w0 + 1) (_w1 + 1)} x y ↔ Eq.{max (_w0 + 1) (_w1 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} X inst F x) (@OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} X inst F y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ext; exact _h⟩
@[simp] theorem _mtSimp_49.{_w0,_w1} : ∀ {X : Type _w0} [inst : TopologicalSpace.{_w0} X] {F : X → Type _w1} (self : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F) {x y z : X} (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} x y) (q : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} y z) (a : F x), Eq.{_w1 + 1} ((OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} self (Path.Homotopic.Quotient.trans.{_w0} p q)) a) ((OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} self q) ((OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} self p) a)) := @_root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_trans.{_w0,_w1}
namespace PathAction
universe v
section
variable {F : X → Type v} (T : PathAction F)
@[simp] theorem act_refl (x : X) : T.act (refl x) = .refl _ :=
  Equiv.ext fun a => (T.act (refl x)).injective
    (by rw [← act_trans, refl_trans]; rfl)
@[simp] theorem act_symm (p : πpath x y) : T.act p.symm = (T.act p).symm :=
  Equiv.ext fun a => (T.act p).injective (by rw [← act_trans]; simp)
theorem act_cast (p : πpath w x) (h : y = w) (k : z = x) (a : F y) :
    T.act (p.cast h k) a = (k ▸ T.act p (h ▸ a)) := by subst_vars; simp
public def loops (x : X) : FundamentalGroup X x →* Equiv.Perm (F x) where
  toFun := T.act
  map_one' := T.act_refl x
  map_mul' p q := Equiv.ext (T.act_trans q p)
@[simp] theorem loops_apply (p : FundamentalGroup X x) : T.loops x p = T.act p := rfl
open CategoryTheory
public def functor : FundamentalGroupoid X ⥤ Type v where
  obj x := F x.as
  map p := (T.act p).toIso.hom
  map_id x := by
    change (T.act (refl x.as)).toIso.hom = _
    rw [act_refl]
    rfl
  map_comp p q := by ext a; exact T.act_trans p q a
public def ofFunctor (F : FundamentalGroupoid X ⥤ Type v) :
    PathAction (fun x => F.obj ⟨x⟩) where
  act p := (asIso (F.map p)).toEquiv
  act_trans {x y z} p q a :=
    ConcreteCategory.congr_hom
      (F.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) p q) a
theorem functor_ofFunctor (F : FundamentalGroupoid X ⥤ Type v) :
    (ofFunctor F).functor = F := by rfl
theorem ofFunctor_functor : ofFunctor T.functor = T := by apply PathAction.ext; funext x y p; ext a; rfl
end
section
variable {A : Type*} (ρ : FundamentalGroup X x →* Equiv.Perm A)
open scoped Classical in
public def ofLoops : PathAction (fun _ : X => A) where
  act {y z} p := if h : Joined x y then
    ρ ((ProPath.route h).trans (p.trans (ProPath.route (h.trans (ProPath.joined_path p))).symm))
    else .refl _
  act_trans {y z w} p q a := by
    by_cases h : Joined x y
    · rw [dif_pos h, dif_pos (h.trans (ProPath.joined_path p)), dif_pos h,
          ← Equiv.Perm.mul_apply, ← map_mul, FundamentalGroup.mul_def]
      simp
    · have h' : ¬ Joined x z := fun i => h (i.trans (ProPath.joined_path p).symm)
      simp [h, h']
@[simp] theorem ofLoops_loop (p : πpath x x) :
    (ofLoops ρ).act p = ρ p := by
  simp [ofLoops, Joined.refl]
end
variable {F : X → Type u} (T : PathAction F)
theorem exists_proAct [Finite (F x)] :
    ∃ g : ProPath x y → F x ≃ F y,
      IsLocallyConstant g ∧ ∀ p, g (.of p) = T.act p := by
  let : TopologicalSpace (F x ≃ F y) := ⊥
  have : DiscreteTopology (F x ≃ F y) := ⟨rfl⟩
  let : TopologicalSpace (Equiv.Perm (F x)) := ⊥
  have : DiscreteTopology (Equiv.Perm (F x)) := ⟨rfl⟩
  simp only [IsLocallyConstant.iff_continuous]
  exact ProPath.extendable_of_hom (T.loops x)
    (fun p q => q.trans (T.act p)) (fun _ => continuous_of_discreteTopology)
    (fun l p => (Equiv.ext (T.act_trans l p)).symm)
variable [Finite (F x)]
public def proAct : ProPath x y → F x ≃ F y :=
  T.exists_proAct.choose
theorem isLocallyConstant_proAct : IsLocallyConstant (T.proAct (x := x) (y := y)) :=
  T.exists_proAct.choose_spec.1
theorem lc (a : F x) : IsLocallyConstant (fun p : ProPath x y => T.proAct p a) :=
  T.isLocallyConstant_proAct.comp (fun e => e a)
@[simp] theorem proAct_of (p : πpath x y) :
    T.proAct (.of p) = T.act p := T.exists_proAct.choose_spec.2 _
@[simp] theorem proAct_refl :
    T.proAct (.refl x) = .refl _ := by rw [← ProPath.of_refl, proAct_of, act_refl]
@[simp] theorem proAct_trans [Finite (F y)] (p : ProPath x y) (q : ProPath y z) (a : F x) :
    T.proAct (p.trans q) a = T.proAct q (T.proAct p a) := by
  induction p,q using ProPath.induction₂
  · let : TopologicalSpace (F z) := ⊥
    have : DiscreteTopology (F z) := ⟨rfl⟩
    exact isClosed_eq ((T.lc a).continuous.comp ProPath.continuous_trans)
      ((((T.lc a).comp_continuous continuous_fst).prodMk
        (T.isLocallyConstant_proAct.comp_continuous continuous_snd)).comp
          (fun b => b.2 b.1)).continuous
  · simp only [← ProPath.of_trans, proAct_of, act_trans]
@[simp] theorem proAct_symm [Finite (F y)] (p : ProPath x y) :
    T.proAct p.symm = (T.proAct p).symm :=
  Equiv.ext fun a => (T.proAct p).injective (by rw [← proAct_trans]; simp)
end PathAction
namespace ProPath
theorem eq_refl_of_forall_proAct (p : ProPath x x)
    (h : ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
      T.proAct p a = a) : p = refl x := by
  by_contra hne
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (X := ProPath x x)) (show 1 ∈ ({p} : Set _)ᶜ from Ne.symm hne)
  let A := ProPath x x ⧸ N.toSubgroup
  let q : ProPath x x →* A := QuotientGroup.mk' _
  have : Finite A := by unfold A; infer_instance
  have : DiscreteTopology A := by unfold A; infer_instance
  let T := PathAction.ofLoops ((MulAction.toPermHom A A).comp (q.comp (ofLoop x)))
  have hq (r : ProPath x x) : T.proAct r 1 = q r := by
    induction r using induction with
    | closed => exact isClosed_eq (T.lc 1).continuous QuotientGroup.continuous_mk
    | of l =>
      rw [PathAction.proAct_of, PathAction.ofLoops_loop]
      exact mul_one (q (of l))
  exact hN ((QuotientGroup.eq_one_iff _).mp ((hq p).symm.trans (h A T 1))) rfl
theorem ext {p q : ProPath x y}
    (h : ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
      T.proAct p a = T.proAct q a) : p = q := by
  apply (trans_right_cancel_iff _ _ q.symm).mp
  rw [trans_symm]
  exact eq_refl_of_forall_proAct _ fun A _ T a => by
    rw [PathAction.proAct_trans, h A, ← PathAction.proAct_trans, trans_symm,
      PathAction.proAct_refl]
    rfl
theorem exists_of_eq {A : Type*} {g : ProPath x y → A}
    (hg : IsLocallyConstant g) (p : ProPath x y) :
    ∃ q, g (of q) = g p :=
  denseRange_of.exists_mem_open (hg {g p}) ⟨p, show g p = g p from rfl⟩
universe v
theorem continuous_of_lc {D : Type*} [TopologicalSpace D]
    [CompactSpace X] {f : D → X}
    (h : ∀ x y : X, (∀ (A : Type v) (g : X → A),
      IsLocallyConstant g → IsLocallyConstant (g ∘ f) → g x = g y) → x = y) :
    Continuous f := by
  let ι := Σ A : Type v, {g : X → A // IsLocallyConstant g ∧ IsLocallyConstant (g ∘ f)}
  let (i : ι) : TopologicalSpace i.1 := ⊥
  have (i : ι) : DiscreteTopology i.1 := ⟨rfl⟩
  let G (x : X) (i : ι) : i.1 := i.2.val x
  have hc : Continuous G := continuous_pi fun i => i.2.property.1.continuous
  have hi : Injective G :=
    fun x y e => h x y fun A g h₁ h₂ => congrFun e ⟨A,g,h₁,h₂⟩
  exact (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (continuous_pi fun i => i.2.property.2.continuous)
theorem continuous_iff {D : Type*} [TopologicalSpace D] {f : D → ProPath x y} :
    Continuous f ↔
      ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
        IsLocallyConstant (fun d => T.proAct (f d) a) :=
  ⟨fun hf _ _ T a => (T.lc a).comp_continuous hf,
   fun h => continuous_of_lc fun _ _ he => ext fun A _ T a =>
     he A _ (T.lc a) (h A T a)⟩
end ProPath
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Covering ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Set Function Topology
namespace πpath
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}
theorem map_congr (p : πpath x y) {f g : C(X,Y)} (h : ∀ a, f a = g a) :
    p.map f = (p.map g).cast (h x) (h y) := by
  have := ContinuousMap.ext h
  subst f
  simp
end πpath
public abbrev Pfiber {E X : Type*} (f : E → X) (x : X) := ↥(f ⁻¹' {x})
namespace PathAction
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {F : X → Type*} {G : X → Type*} {H : X → Type*} (T : PathAction F) (S : PathAction G)
public def Map (g : ∀ x, F x → G x) : Prop :=
  ∀ ⦃x y⦄ (p : πpath x y) (a : F x), S.act p (g x a) = g y (T.act p a)
public structure Iso where
  e (x : X) : F x ≃ G x
  commutes {x y : X} (p : πpath x y) (a : F x) : S.act p (e x a) = e y (T.act p a)
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.ext.{_w0,_w1,_w2} : ∀ {X : Type _w0} {inst : TopologicalSpace.{_w0} X} {F : X → Type _w1} {G : X → Type _w2} {T : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F} {S : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w2} G} {x y : OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.{_w0, _w1, _w2} T S}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.e.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.e.{_w0, _w1, _w2} y) → Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.ext_iff.{_w0,_w1,_w2} : ∀ {X : Type _w0} {inst : TopologicalSpace.{_w0} X} {F : X → Type _w1} {G : X → Type _w2} {T : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F} {S : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w2} G} {x y : OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.{_w0, _w1, _w2} T S}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.e.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.e.{_w0, _w1, _w2} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.ext; exact _h⟩
namespace Iso
variable {T S} {R : PathAction H}
public def refl (T : PathAction F) : Iso T T where
  e _ := .refl _
  commutes _ _ := rfl
public def symm (i : Iso T S) : Iso S T where
  e x := (i.e x).symm
  commutes {x y} p a := (i.e y).injective (by rw [← i.commutes]; simp)
public def trans (i : Iso T S) (j : Iso S R) : Iso T R where
  e x := (i.e x).trans (j.e x)
  commutes p a := (j.commutes p _).trans (congrArg _ (i.commutes p a))
@[simp] theorem symm_e (i : Iso T S) (x) : i.symm.e x = (i.e x).symm := rfl
@[simp] theorem trans_e (i : Iso T S) (j : Iso S R) (x) :
    (i.trans j).e x = (i.e x).trans (j.e x) := rfl
end Iso
public def rename (e : ∀ x, F x ≃ G x) : PathAction G where
  act {x y} p := (e x).symm.trans ((T.act p).trans (e y))
  act_trans := by simp
public def renameIso (e : ∀ x, F x ≃ G x) : Iso T (T.rename e) where
  e := e
  commutes p a := by simp [rename]
public def pull (f : C(Y,X)) : PathAction (fun y => F (f y)) where
  act p := T.act (p.map f)
  act_trans := by simp
section
variable [PathConnectedSpace X]
theorem map_of_loops (k : F x → G x)
    (hk : ∀ (p : πpath x x) a, S.act p (k a) = k (T.act p a)) :
    ∃! f, Map T S f ∧ f x = k := by
  let p (y : X) := ProPath.route (PathConnectedSpace.joined x y)
  let f y a := S.act (p y) (k (T.act (p y).symm a))
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro y z q a
    apply (S.act (p z).symm).injective
    unfold f
    rw [← act_trans, ← act_trans, hk]
    simp
  · simp [f, p]
  · rintro g ⟨hg,h⟩
    funext y a
    unfold f
    rw [← h, hg]
    simp
public def isoOfLoops (e : F x ≃ G x)
    (he : ∀ (p : πpath x x) a, S.act p (e a) = e (T.act p a)) :
    {i : Iso T S // i.e x = e} :=
  let f := (map_of_loops T S e he).exists.choose
  have hf : Map T S f ∧ f x = e := (map_of_loops T S e he).exists.choose_spec
  have hb y : Bijective (f y) := by
    let p := ProPath.route (PathConnectedSpace.joined x y)
    have : f y = S.act p ∘ e ∘ T.act p.symm := by
      funext a; rw [Function.comp_apply, Function.comp_apply, ← hf.2, hf.1]; simp
    rw [this]
    exact (S.act p).bijective.comp (e.bijective.comp (T.act p.symm).bijective)
  ⟨⟨fun y => Equiv.ofBijective _ (hb y), fun p a => hf.1 p a⟩, Equiv.ext (congrFun hf.2)⟩
end
end PathAction
namespace Covering
variable {E D X Y : Type*}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} (hp : IsCoveringMap p) {x y : X}
public def action : PathAction (Pfiber p) :=
  PathAction.ofFunctor hp.monodromyFunctor
@[simp] theorem act (γ : πpath x y) (a : Pfiber p x) :
    (action hp).act γ a = hp.monodromy γ a := rfl
theorem monodromy_eq_iff (γ : πpath x y) (a : Pfiber p x) (b : Pfiber p y) :
    hp.monodromy γ a = b ↔
      ∃ Γ : πpath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  refine ⟨?_, fun ⟨Γ,h⟩ => hp.monodromy_eq_of_map_eq Γ h⟩
  rintro rfl
  exact ⟨_, hp.map_liftPathQuotient ..⟩
theorem monodromy_lift (f : C(Y,X)) (g : Y → E) (hc : Continuous g)
    (h : ∀ y, p (g y) = f y) {u v : Y} (γ : πpath u v) :
    hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩ := by
  exact hp.monodromy_eq_of_map_eq (γ.map ⟨g,hc⟩)
    (Path.Homotopic.Quotient.map_comp.symm.trans (πpath.map_congr _ h))
theorem continuous_lift_iff [LocallyPathConnectedSpace Y]
    (f : C(Y,X)) (g : Y → E) (h : ∀ y, p (g y) = f y) :
    Continuous g ↔ ∀ ⦃u v : Y⦄ (γ : πpath u v),
      hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩ := by
  refine ⟨fun hc _ _ => monodromy_lift hp f g hc h, fun hg =>
    continuous_iff_continuousAt.mpr fun u => ?_⟩
  obtain ⟨e,hu,rfl⟩ := hp.isLocalHomeomorph (g u)
  obtain ⟨s,⟨hs,hc⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis u).mem_iff.mp
    ((e.open_target.preimage f.continuous).mem_nhds (show f u ∈ _ from h u ▸ e.map_source hu))
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hc
  let i : C(s,Y) := ⟨_,continuous_subtype_val⟩
  let a : s := ⟨u,mem_of_mem_nhds hs⟩
  let k := e.symm ∘ f
  have hk : ContinuousOn k s := e.continuousOn_symm.comp f.continuous.continuousOn hsub
  have hk' (v : s) : e (k v) = (f.comp i) v := e.right_inv (hsub v.property)
  have he : (⟨k a,hk' a⟩ : Pfiber e ((f.comp i) a)) = ⟨g a,h a⟩ := by
    exact Subtype.ext (show e.symm (f u) = g u by rw [← h, e.left_inv hu])
  refine (hk.congr ?_).continuousAt hs
  intro v hv
  let γ := ProPath.route (PathConnectedSpace.joined a ⟨v,hv⟩)
  have hl := monodromy_lift hp _ _ hk.domRestrict hk' γ
  erw [he, Path.Homotopic.Quotient.map_comp] at hl
  exact congrArg Subtype.val ((hg (γ.map i)).symm.trans hl)
theorem locallyPath_of_localHomeomorph [LocallyPathConnectedSpace X]
    (hl : IsLocalHomeomorph p) : LocallyPathConnectedSpace E := by
  refine ⟨fun a => ⟨fun s => ⟨fun hs => ?_,
    fun ⟨_,⟨ht,_⟩,h⟩ => Filter.mem_of_superset ht h⟩⟩⟩
  obtain ⟨e,ha,rfl⟩ := hl a
  have hmap := e.symm.map_nhds_eq (e.map_source ha)
  rw [e.left_inv ha] at hmap
  rw [← hmap, Filter.mem_map] at hs
  obtain ⟨t,⟨ht,hc⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis _).mem_iff.mp
    (Filter.inter_mem hs (e.open_target.mem_nhds (e.map_source ha)))
  refine ⟨e.symm '' t, ⟨?_, hc.image' (e.continuousOn_symm.mono (subset_inter_iff.mp hsub).2)⟩,
    image_subset_iff.mpr (subset_inter_iff.mp hsub).1⟩
  rw [← hmap]
  exact Filter.image_mem_map ht
include hp in
theorem locallyPath [LocallyPathConnectedSpace X] : LocallyPathConnectedSpace E :=
  locallyPath_of_localHomeomorph hp.isLocalHomeomorph
section
variable {q : D → Y} (hq : IsCoveringMap q)
public def fiberMap {f : X → Y} {g : E → D} (h : ∀ a, q (g a) = f (p a))
    (x : X) (a : Pfiber p x) : Pfiber q (f x) :=
  ⟨g a, (h _).trans (congrArg f a.property)⟩
theorem monodromy_natural (f : C(X,Y)) {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = f (p a))
    (γ : πpath x y) (a : Pfiber p x) :
    hq.monodromy (γ.map f) (fiberMap h x a) =
      fiberMap h y (hp.monodromy γ a) := by
  let Γ := hp.liftPathQuotient γ a
  apply hq.monodromy_eq_of_map_eq (Γ.map ⟨g,hc⟩)
  erw [← Path.Homotopic.Quotient.map_comp, πpath.map_congr Γ
    (f := (ContinuousMap.mk q hq.continuous).comp ⟨g,hc⟩)
    (g := f.comp ⟨p,hp.continuous⟩) h, Path.Homotopic.Quotient.map_comp,
    hp.map_liftPathQuotient γ a]
  erw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
  rfl
theorem map_fiberMap (f : C(X,Y)) {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = f (p a)) :
    (action hp).Map ((action hq).pull f) (fiberMap h) :=
  fun _ _ => monodromy_natural hp hq f hc h
public def total {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x)) (a : E) : D :=
  g (p a) ⟨a,rfl⟩
omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_proj {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (a : E) : q (total g a) = f (p a) :=
  (g (p a) ⟨a,rfl⟩).property
omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_apply {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (a : Pfiber p x) : total g a = (g x a).val := by
  obtain ⟨a,ha⟩ := a
  change p a = x at ha
  subst x
  rfl
theorem continuous_total [LocallyPathConnectedSpace X]
    (f : C(X,Y)) (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (h : (action hp).Map ((action hq).pull f) g) :
    Continuous (total g) := by
  have := locallyPath hp
  refine (continuous_lift_iff hq (f.comp ⟨p,hp.continuous⟩) _ (total_proj g)).mpr
    (fun {a b} Γ => ?_)
  rw [Path.Homotopic.Quotient.map_comp]
  exact (h _ ⟨a,rfl⟩).trans (congrArg _ (hp.monodromy_map Γ))
end
section
variable {q : D → X} (hq : IsCoveringMap q)
public def fiberOver {g : E → D} (h : ∀ a, q (g a) = p a)
    (x : X) : Pfiber p x → Pfiber q x :=
  fiberMap (f := id) h x
theorem map_fiberOver {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = p a) :
    (action hp).Map (action hq) (fiberOver h) := by
  intro x y γ a
  have := monodromy_natural hp hq (.id X) hc h γ a
  rw [πpath.map_id] at this
  exact this
public def isoFiberOver (g : E ≃ₜ D) (h : ∀ a, q (g a) = p a) :
    (action hp).Iso (action hq) where
  e x := g.toEquiv.subtypeEquiv (fun a => by simp [h])
  commutes γ a := map_fiberOver hp hq g.continuous h γ a
variable [LocallyPathConnectedSpace X]
theorem exists_continuous (g : ∀ x, Pfiber p x → Pfiber q x)
    (h : (action hp).Map (action hq) g) :
    ∃ f : E → D, Continuous f ∧ (∀ a, q (f a) = p a) ∧
      ∀ x (a : Pfiber p x), f a = (g x a).val := by
  refine ⟨total (f := id) g, continuous_total hp hq (.id X) g ?_,
    total_proj (f := id) g, fun _ => total_apply (f := id) g⟩
  intro x y γ a
  change (action hq).act (γ.map (.id X)) _ = _
  rw [πpath.map_id]
  exact h γ a
theorem exists_homeo (i : (action hp).Iso (action hq)) :
    ∃ f : E ≃ₜ D, (∀ a, q (f a) = p a) ∧
      ∀ x (a : Pfiber p x), f a = (i.e x a).val := by
  obtain ⟨f,cf,hf,ef⟩ := exists_continuous hp hq (fun x => i.e x) (fun _ _ => i.commutes)
  obtain ⟨g,cg,_,eg⟩ := exists_continuous hq hp (fun x => i.symm.e x)
    (fun _ _ => i.symm.commutes)
  refine ⟨⟨⟨f,g,?_,?_⟩,cf,cg⟩,hf,ef⟩
  · intro a
    rw [show f a = _ from ef (p a) ⟨a,rfl⟩, eg]
    simp
  · intro b
    rw [show g b = _ from eg (q b) ⟨b,rfl⟩, ef]
    simp
theorem exists_continuous_loops [PathConnectedSpace X]
    (k : Pfiber p x → Pfiber q x)
    (hk : ∀ (γ : πpath x x) a, hq.monodromy γ (k a) = k (hp.monodromy γ a)) :
    ∃ f : E → D, Continuous f ∧ (∀ a, q (f a) = p a) ∧
      ∀ a : Pfiber p x, f a = (k a).val := by
  obtain ⟨g,⟨hg,rfl⟩,_⟩ := PathAction.map_of_loops (action hp) (action hq) k hk
  obtain ⟨f, cf, hf, ef⟩ := exists_continuous hp hq g hg
  exact ⟨f, cf, hf, ef x⟩
theorem exists_homeo_loops [PathConnectedSpace X]
    (e : Pfiber p x ≃ Pfiber q x)
    (he : ∀ (γ : πpath x x) a, hq.monodromy γ (e a) = e (hp.monodromy γ a)) :
    ∃ f : E ≃ₜ D, (∀ a, q (f a) = p a) ∧ ∀ a : Pfiber p x, f a = (e a).val := by
  obtain ⟨i,rfl⟩ := PathAction.isoOfLoops (action hp) (action hq) e he
  obtain ⟨f,hf,ef⟩ := exists_homeo hp hq i
  exact ⟨f,hf,ef x⟩
end
theorem exists_monodromy_eq (a : Pfiber p x) (b : Pfiber p y) :
    (∃ γ, hp.monodromy γ a = b) ↔ Joined a.val b.val := by
  simp only [monodromy_eq_iff]
  constructor
  · rintro ⟨γ,Γ,_⟩
    exact ProPath.joined_path Γ
  · intro h
    let Γ := ProPath.route h
    refine ⟨(Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm, Γ, ?_⟩
    erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
theorem connected_iff [LocallyPathConnectedSpace X] :
    ConnectedSpace E ↔ (∃ x, Nonempty (Pfiber p x)) ∧
      ∀ (x y : X) (a : Pfiber p x) (b : Pfiber p y), ∃ γ, hp.monodromy γ a = b := by
  have := locallyPath hp
  simp only [exists_monodromy_eq]
  constructor
  · intro h
    have : PathConnectedSpace E := .of_locallyPathConnectedSpace
    obtain ⟨a⟩ := h.toNonempty
    exact ⟨⟨_, ⟨⟨a,rfl⟩⟩⟩, fun _ _ _ _ => PathConnectedSpace.joined _ _⟩
  · rintro ⟨⟨x,⟨a⟩⟩,h⟩
    have : PathConnectedSpace E := ⟨⟨a⟩, fun b c => h _ _ ⟨b,rfl⟩ ⟨c,rfl⟩⟩
    infer_instance
end Covering
universe u
variable {E D X Y : Type u}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {x y : X}
namespace PathAction
variable {F : X → Type u} {G : Y → Type u}
  {T : PathAction F} {S : PathAction G}
theorem Map.proAct_pull {f : C(X,Y)} {g : ∀ x, F x → G (f x)}
    (h : T.Map (S.pull f) g) [Finite (F x)] [Finite (G (f x))]
    (p : ProPath x y) (a : F x) :
    S.proAct (p.map f) (g x a) = g y (T.proAct p a) := by
  induction p using ProPath.induction
  · let : TopologicalSpace (G (f y)) := ⊥
    have : DiscreteTopology (G (f y)) := ⟨rfl⟩
    exact isClosed_eq ((S.lc _).continuous.comp (ProPath.continuous_map f))
      ((T.lc a).comp (g y)).continuous
  · rw [ProPath.map_of, proAct_of, proAct_of]
    exact h _ _
variable {H : X → Type u} {R : PathAction H} [Finite (F x)] [Finite (H x)]
theorem Map.proAct {g : ∀ x, F x → H x} (h : T.Map R g)
    (p : ProPath x y) (a : F x) :
    R.proAct p (g x a) = g y (T.proAct p a) := by
  induction p using ProPath.induction
  · let : TopologicalSpace (H y) := ⊥
    have : DiscreteTopology (H y) := ⟨rfl⟩
    exact isClosed_eq (R.lc _).continuous ((T.lc a).comp (g y)).continuous
  · rw [proAct_of, proAct_of]
    exact h _ _
theorem Iso.proAct (i : Iso T R) (p : ProPath x y) (a : F x) :
    R.proAct p (i.e x a) = i.e y (T.proAct p a) :=
  Map.proAct (g := fun x => i.e x) (fun _ _ => i.commutes) p a
end PathAction
namespace Covering
variable {p : E → X} (hp : IsCoveringMap p)
theorem proAct_eq_iff [Finite (Pfiber p x)] (γ : ProPath x y)
    (a : Pfiber p x) (b : Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃ Γ : ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  constructor
  · induction γ using ProPath.induction
    · erw [show {γ | (action hp).proAct γ a = b → _} =
          {γ | (action hp).proAct γ a ≠ b} ∪
          {γ | γ.cast a.property b.property ∈
            Set.range (ProPath.map ⟨p,hp.continuous⟩)} from
            Set.ext fun _ => imp_iff_not_or]
      exact ((action hp).lc a {b}).isClosed_compl.union
        ((isCompact_range (ProPath.continuous_map _)).isClosed.preimage (ProPath.continuous_cast _ _))
    · intro h
      rw [PathAction.proAct_of, act, monodromy_eq_iff] at h
      obtain ⟨Γ,h⟩ := h
      refine ⟨.of Γ, ?_⟩
      rw [ProPath.map_of, h]
      erw [ProPath.of_cast]
  · rintro ⟨Γ,h⟩
    have hγ : γ = (Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm := by
      rw [h]
      erw [ProPath.cast_cast, ProPath.cast_rfl]
    suffices hLift : ∀ Δ : ProPath a.val b.val,
        (action hp).proAct ((Δ.map ⟨p, hp.continuous⟩).cast a.property.symm b.property.symm) a = b by
      rw [hγ]
      exact hLift Γ
    clear h hγ Γ γ
    intro Γ
    induction Γ using ProPath.induction
    · exact (((action hp).lc a).comp_continuous
        ((ProPath.continuous_cast a.property.symm b.property.symm).comp
          (ProPath.continuous_map (x := a.val) (y := b.val) ⟨p, hp.continuous⟩))).isClosed_fiber b
    · rw [ProPath.map_of, ← ProPath.of_cast, PathAction.proAct_of, act, monodromy_eq_iff]
      rename_i Γ
      refine ⟨Γ, ?_⟩
      erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
section
variable {F : E → Type u} (T : PathAction F)
public abbrev IndFiber (p : E → X) (F : E → Type u) (x : X) := Σ a : Pfiber p x, F a
public def indMap (γ : πpath x y) (b : IndFiber p F x) : IndFiber p F y :=
  ⟨hp.monodromy γ b.1, T.act (hp.liftPathQuotient γ b.1) b.2⟩
theorem indMap_eq {γ : πpath x y} {a : Pfiber p x} {b : Pfiber p y}
    (Γ : πpath a.val b.val)
    (h : Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property)
    (i : F a) : indMap hp T γ ⟨a,i⟩ = ⟨b,T.act Γ i⟩ := by
  have := hp.monodromy_eq_of_map_eq Γ h
  subst b
  have h' : Γ = hp.liftPathQuotient γ a :=
    hp.injective_path_homotopic_map _ _ (h.trans (hp.map_liftPathQuotient ..).symm)
  subst Γ
  rfl
@[simp] theorem indMap_refl (b : IndFiber p F x) :
    indMap hp T (.refl x) b = b := by
  obtain ⟨⟨a,h⟩,i⟩ := b
  change p a = x at h
  subst x
  simpa using indMap_eq hp T (a := ⟨a,rfl⟩) (b := ⟨a,rfl⟩)
    (γ := .refl _) (.refl a) rfl i
theorem indMap_trans {z : X} (γ : πpath x y) (δ : πpath y z) (b : IndFiber p F x) :
    indMap hp T (γ.trans δ) b = indMap hp T δ (indMap hp T γ b) := by
  obtain ⟨a,i⟩ := b
  rw [indMap_eq hp T
    ((hp.liftPathQuotient γ a).trans (hp.liftPathQuotient δ (hp.monodromy γ a))) _ i,
    T.act_trans]
  · rfl
  · rw [πpath.map_trans, hp.map_liftPathQuotient, hp.map_liftPathQuotient]
    erw [← πpath.cast_trans]
public def induced : PathAction (IndFiber p F) where
  act γ :=
    { toFun := indMap hp T γ
      invFun := indMap hp T γ.symm
      left_inv _ := by simp [← indMap_trans]
      right_inv _ := by simp [← indMap_trans] }
  act_trans := indMap_trans hp T
theorem map_induced : T.Map ((induced hp T).pull ⟨p,hp.continuous⟩)
    (fun a i => ⟨⟨a,rfl⟩,i⟩) :=
  fun a b γ => indMap_eq hp T (γ := γ.map ⟨p,hp.continuous⟩) (a := ⟨a,rfl⟩) (b := ⟨b,rfl⟩) γ (by simp)
theorem proAct_induced {a b : E} [Finite (Pfiber p (p a))] [∀ a, Finite (F a)]
    (Γ : ProPath a b) (i : F a) :
    (induced hp T).proAct (Γ.map ⟨p,hp.continuous⟩) ⟨⟨a,rfl⟩,i⟩ =
      ⟨⟨b,rfl⟩,T.proAct Γ i⟩ :=
  (map_induced hp T).proAct_pull _ _
end
theorem proMap_injective (a b : E) [Finite (Pfiber p (p a))] :
    Injective (ProPath.map ⟨p,hp.continuous⟩ : ProPath a b → _) := by
  intro γ δ h
  apply ProPath.ext
  intro A hA T i
  have e := proAct_induced hp T γ i
  rw [h, proAct_induced] at e
  exact congrArg (fun b : IndFiber p (fun _ => A) (p b) => b.2) e.symm
theorem proAct_eq_iff_unique [Finite (Pfiber p x)] (γ : ProPath x y)
    (a : Pfiber p x) (b : Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃! Γ : ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  have : Finite (Pfiber p (p a)) := by rw [show p a = x from a.property]; infer_instance
  rw [proAct_eq_iff]
  exact ⟨fun ⟨Γ,h⟩ => ⟨Γ,h, fun _ h' => proMap_injective hp _ _ (h'.trans h.symm)⟩,
    ExistsUnique.exists⟩
include hp in
theorem t2Space [T2Space X] : T2Space E := by
  constructor
  intro a b h
  by_cases he : p a = p b
  · exact hp.isSeparatedMap a b he h
  obtain ⟨s, t, hs, ht, ha, hb, hd⟩ := t2_separation he
  exact ⟨_, _, hs.preimage hp.continuous, ht.preimage hp.continuous, ha, hb, hd.preimage _⟩
end Covering
public structure FinCovering (p : E → X) : Prop where
  covering : IsCoveringMap p
  finite_fiber (x : X) : (p ⁻¹' {x}).Finite
namespace FinCovering
open TopologicalSpace
variable {p : E → X} (h : FinCovering p)
include h
theorem finite (x : X) : Finite (Pfiber p x) := h.finite_fiber _
theorem proper : IsProperMap p := by
  have hl (x : X) : ∃ s : Opens X, x ∈ s ∧ IsClosedMap ((s : Set X).restrictPreimage p) := by
    have : Finite (p ⁻¹' {x}) := h.finite x
    obtain ⟨_,s,hx,ho,_,e,he⟩ := h.covering x
    refine ⟨⟨s,ho⟩,hx, ?_⟩
    have hh : s.restrictPreimage p = Prod.fst ∘ e := funext fun a => Subtype.ext (he a).symm
    exact hh ▸ isClosedMap_fst_of_compactSpace.comp e.isClosedMap
  choose s hs hc using hl
  have hu : IsOpenCover s := .mk (top_unique fun x _ => le_iSup s x (hs x))
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h.covering.continuous, hu.isClosedMap_iff_restrictPreimage.mpr hc,
     fun x => (h.finite_fiber x).isCompact⟩
omit h in
theorem of_proper [T2Space E] (hp : IsProperMap p) (hl : IsLocalHomeomorph p) :
    FinCovering p := by
  have he (a) : ∃ e : OpenPartialHomeomorph E X, a ∈ e.source ∧ (e : E → X) = p := by
    obtain ⟨e,ha,h⟩ := hl a
    exact ⟨e,ha,h.symm⟩
  have hf x : (p ⁻¹' {x}).Finite :=
    (hp.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph p Subset.rfl (fun a _ => he a))
  exact ⟨fun x => hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph (hf x)
    (fun a _ => he a), hf⟩
theorem comp [T2Space X] {q : D → E} (k : FinCovering q) :
    FinCovering (p ∘ q) :=
  have := Covering.t2Space h.covering
  have := Covering.t2Space k.covering
  of_proper (h.proper.comp k.proper) (h.covering.isLocalHomeomorph.comp k.covering.isLocalHomeomorph)
theorem of_comp [T2Space X] {q : D → E} (hc : Continuous q) (k : FinCovering (p ∘ q)) :
    FinCovering q :=
  have := Covering.t2Space h.covering
  have := Covering.t2Space k.covering
  of_proper (isProperMap_of_comp_of_t2 hc h.covering.continuous k.proper)
    (k.covering.isLocalHomeomorph.of_comp h.covering.isLocalHomeomorph hc)
omit h in
theorem subtype [T2Space X] {s : Set X} (hs : IsClopen s) :
    FinCovering (Subtype.val : s → X) :=
  of_proper hs.isClosed.isClosedEmbedding_subtypeVal.isProperMap
    hs.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
theorem restrictPreimage (s : Set X) : FinCovering (s.restrictPreimage p) where
  covering := h.covering.restrictPreimage s
  finite_fiber x := ((h.finite_fiber x).preimage Subtype.val_injective.injOn).subset
    (fun _ h => congrArg Subtype.val h)
end FinCovering
namespace Covering
variable {p : E → X} (hp : IsCoveringMap p)
section
variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
theorem covering_fst : IsCoveringMap (Prod.fst : X × A → X) := by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A)
  let e : ((Prod.fst : X × A → X) ⁻¹' univ) ≃ₜ ↥(univ : Set X) × A :=
    { toFun := fun a => (⟨a.val.1,trivial⟩,a.val.2)
      invFun := fun a => ⟨(a.1,a.2),trivial⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨inferInstance,univ,trivial,isOpen_univ,isOpen_univ,e,fun _ => rfl⟩
theorem monodromy_fst (γ : πpath x y) (a : A) :
    (covering_fst A).monodromy γ ⟨(x,a),rfl⟩ = ⟨(y,a),rfl⟩ := by
  simpa using monodromy_lift (covering_fst A) (.id X) (·,a) (by fun_prop) (fun _ => rfl) γ
end
theorem trivial_of_monodromy [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) (h : ∀ (γ : πpath x x) (a : Pfiber p x), hp.monodromy γ a = a) :
    ∃ e : E ≃ₜ (X × Pfiber p x), ∀ a, (e a).1 = p a := by
  have := (hp x).discreteTopology_fiber
  let e : Pfiber p x ≃ Pfiber (Prod.fst : X × Pfiber p x → X) x :=
    { toFun := fun a => ⟨(x,a),rfl⟩
      invFun := fun a => a.val.2
      left_inv _ := rfl
      right_inv a := Subtype.ext (Prod.ext a.property.symm rfl) }
  obtain ⟨f,hf,_⟩ := exists_homeo_loops hp (covering_fst _) e (fun γ a => by
    rw [h]
    exact monodromy_fst _ γ a)
  exact ⟨f,hf⟩
include hp in
theorem trivial_of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) : ∃ e : E ≃ₜ (X × Pfiber p x), ∀ a, (e a).1 = p a :=
  trivial_of_monodromy hp x (fun γ a => by
    rw [Subsingleton.elim γ (.refl x), hp.monodromy_refl]; rfl)
end Covering
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.IsChange ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TensorProduct Module
variable {R S T K A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]
public def Sol.pre (σ : R →+* S) (f : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r))
    {g : S →+* K} (x : Sol g B) : Sol (g.comp σ) A :=
  ⟨x.toRingHom.comp f, fun r => by simp [hf]⟩
public structure IsChange (σ : R →+* S) (f : A →+* B) : Prop where
  commutes (r : R) : f (algebraMap R A r) = algebraMap S B (σ r)
  bijective {K : Type} [CommRing K] (g : S →+* K) :
    Function.Bijective (Sol.pre σ f commutes (g := g))
namespace IsChange
variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)
public def sol (g : S →+* K) : Sol g B ≃ Sol (g.comp σ) A :=
  Equiv.ofBijective _ (h.bijective g)
@[simp] theorem sol_apply (g : S →+* K) (x : Sol g B) (a : A) :
    h.sol g x a = x (f a) := rfl
@[simp] theorem sol_symm_apply (g : S →+* K) (x : Sol (g.comp σ) A) (a : A) :
    (h.sol g).symm x (f a) = x a :=
  DFunLike.congr_fun ((h.sol g).apply_symm_apply x) a
public def lift (g : S →+* K) (p : A →+* K) (hp : ∀ r, p (algebraMap R A r) = g (σ r)) : B →+* K :=
  ((h.sol g).symm ⟨p,hp⟩).toRingHom
@[simp] theorem lift_algebraMap (g : S →+* K) (p : A →+* K) (hp) (s : S) :
    h.lift g p hp (algebraMap S B s) = g s := Sol.commutes' _ _
@[simp] theorem lift_apply (g : S →+* K) (p : A →+* K) (hp) (a : A) :
    h.lift g p hp (f a) = p a := h.sol_symm_apply g ⟨p,hp⟩ _
section
include h
theorem sol_ext {g : S →+* K} {x y : Sol g B} (e : ∀ a, x (f a) = y (f a)) : x = y :=
  (h.sol g).injective <| Sol.ext e
theorem hom_ext {x y : B →+* K}
    (e₁ : ∀ s, x (algebraMap S B s) = y (algebraMap S B s))
    (e₂ : ∀ a, x (f a) = y (f a)) : x = y := by
  let g := y.comp (algebraMap S B)
  have : (⟨x,e₁⟩ : Sol g B) = ⟨y, fun _ => rfl⟩ := h.sol_ext e₂
  exact congrArg Sol.toRingHom this
theorem smul (r : R) (a : A) : f (r • a) = σ r • f a := by
  simp [Algebra.smul_def, h.commutes]
end
theorem id (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    IsChange (RingHom.id R) (RingHom.id A) :=
  ⟨fun _ => rfl, fun _ => Function.bijective_id⟩
theorem comp {τ : S →+* T} {f' : B →+* C} (h' : IsChange τ f') (h : IsChange σ f) :
    IsChange (τ.comp σ) (f'.comp f) :=
  ⟨by simp [h.commutes, h'.commutes], fun g =>
    (h.bijective (g.comp τ)).comp (h'.bijective g)⟩
theorem ofEquiv {B' : Type} [CommRing B'] [Algebra R B'] (e : A ≃ₐ[R] B') :
    IsChange (RingHom.id R) e.toAlgHom.toRingHom := by
  refine ⟨e.commutes, fun g => ?_⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(fun x => x.comp e.symm.toAlgHom), ?_, ?_⟩ <;>
    intro x <;> apply Sol.ext <;> intro a <;> simp [Sol.pre]
section Vertical
variable {D E : Type} [CommRing D] [CommRing E]
  [Algebra A D] [Algebra R D] [Algebra B E] [Algebra S E]
  [IsScalarTower R A D] [IsScalarTower S B E]
  {p : D →+* E}
include h
theorem vertical (hp : IsChange f p) : IsChange σ p := by
  refine ⟨fun r => ?_, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply R A D, hp.commutes, h.commutes,
      IsScalarTower.algebraMap_apply S B E]
  · have e₁ : ∀ a, x (p a) = y (p a) := DFunLike.congr_fun e
    apply Sol.ext
    change ∀ a, x.toRingHom a = y.toRingHom a
    refine DFunLike.congr_fun (hp.hom_ext (x := x.toRingHom) (y := y.toRingHom) ?_ e₁)
    change ∀ b, (x.toRingHom.comp (algebraMap B E)) b = (y.toRingHom.comp (algebraMap B E)) b
    refine DFunLike.congr_fun
      (h.hom_ext (x := x.toRingHom.comp (algebraMap B E)) (y := y.toRingHom.comp (algebraMap B E)) ?_ ?_)
    · intro s
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, Sol.coe_toRingHom, Sol.commutes]
    · intro a
      simp only [RingHom.comp_apply, ← hp.commutes, Sol.coe_toRingHom, e₁]
  · let y := (h.sol g).symm (x.comp (IsScalarTower.toAlgHom R A D))
    have u (a : A) : x.toRingHom (algebraMap A D a) = y.toRingHom (f a) := by simp [y]
    refine ⟨⟨hp.lift y.toRingHom x.toRingHom u, fun s => ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    rw [IsScalarTower.algebraMap_apply S B E, hp.lift_algebraMap, y.commutes']
theorem of_vertical (hp : IsChange σ p)
    (hp' : ∀ a, p (algebraMap A D a) = algebraMap B E (f a)) : IsChange f p := by
  refine ⟨hp', fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have u := hp.sol_ext (x := x.restrictScalars S) (y := y.restrictScalars S) (DFunLike.congr_fun e)
    exact Sol.ext fun a => by exact DFunLike.congr_fun u a
  · let t := g.comp (algebraMap S B)
    have ec (r : R) : x.toRingHom (algebraMap R D r) = t (σ r) := by
      rw [IsScalarTower.algebraMap_apply R A D, x.commutes', RingHom.comp_apply, h.commutes]; rfl
    let y := hp.lift t x.toRingHom ec
    refine ⟨⟨y, ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    change ∀ b, (y.comp (algebraMap B E)) b = g b
    refine DFunLike.congr_fun (h.hom_ext ?_ ?_)
    · intro s
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hp.lift_algebraMap]
      rfl
    · intro a
      rw [RingHom.comp_apply, ← hp', hp.lift_apply, x.commutes']
      rfl
end Vertical
section Unique
variable {B' : Type} [CommRing B'] [Algebra S B'] {f' : A →+* B'} (h' : IsChange σ f')
public def compareHom : B →ₐ[S] B' where
  __ := h.lift (algebraMap S B') f' h'.commutes
  commutes' _ := h.lift_algebraMap ..
@[simp] theorem compareHom_apply (a : A) : h.compareHom h' (f a) = f' a := h.lift_apply ..
theorem compareHom_inv :
    (h'.compareHom h).comp (h.compareHom h') = AlgHom.id S B := by
  suffices ((h'.compareHom h).comp (h.compareHom h')).toRingHom = RingHom.id B from
    DFunLike.ext _ _ fun b => by exact DFunLike.congr_fun this b
  apply h.hom_ext <;> simp
public def compare : B ≃ₐ[S] B' :=
  AlgEquiv.ofAlgHom (h.compareHom h') (h'.compareHom h)
    (h'.compareHom_inv h) (h.compareHom_inv h')
@[simp] theorem compare_apply (a : A) : h.compare h' (f a) = f' a := h.compareHom_apply ..
@[simp] theorem compare_symm : (h.compare h').symm = h'.compare h := rfl
end Unique
section Tensor
variable [Algebra R S]
theorem tensor (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    IsChange (algebraMap R S) (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom :=
  ⟨by intro; simp [← IsScalarTower.algebraMap_apply],
    fun _ => Sol.tensorEquiv.bijective⟩
variable (h : IsChange (algebraMap R S) f)
public def tensorEquiv : S ⊗[R] A ≃ₐ[S] B :=
  (tensor R S A).compare h
@[simp] theorem tensorEquiv_tmul (s : S) (a : A) :
    h.tensorEquiv (s ⊗ₜ[R] a) = s • f a := by
  have : h.tensorEquiv (1 ⊗ₜ[R] a) = f a := (tensor R S A).compare_apply h a
  rw [← this, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
theorem of_tensorEquiv (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    IsChange (algebraMap R S) f := by
  have : f = e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
    DFunLike.ext _ _ fun a => (he a).symm
  rw [this]
  exact (ofEquiv e).comp (tensor R S A)
end Tensor
include h in
theorem induction {motive : B → Prop}
    (smul : ∀ s : S, ∀ a : A, motive (s • f a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  obtain ⟨b,rfl⟩ := h.tensorEquiv.surjective b
  induction b with
  | zero => rw [map_zero]; simpa using smul 0 0
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | tmul => rw [h.tensorEquiv_tmul]; apply smul
include h in
theorem span_range : Submodule.span S (Set.range f) = ⊤ := by
  rw [eq_top_iff]
  rintro b -
  induction b using h.induction with
  | smul => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
section Basis
variable {ι : Type*}
public def basis (b : Basis ι R A) : Basis ι S B := by
  letI := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  exact (b.baseChange S).map h'.tensorEquiv.toLinearEquiv
@[simp] theorem basis_apply (b : Basis ι R A) (i : ι) :
    h.basis b i = f (b i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_apply, Basis.baseChange_apply]
  exact (tensor R S A).compare_apply h' _
theorem basis_repr (b : Basis ι R A) (a : A) (i : ι) :
    (h.basis b).repr (f a) i = σ (b.repr a i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply]
  have : h'.tensorEquiv.toLinearEquiv.symm (f a) = 1 ⊗ₜ[R] a := by
    apply h'.tensorEquiv.toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensor R S A).compare_apply h' _).symm
  rw [this, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl
theorem of_basis (b : Basis ι R A) (c : Basis ι S B)
    (comm : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r)) (hc : ∀ i, f (b i) = c i) :
    IsChange σ f := by
  let := σ.toAlgebra
  let u : S ⊗[R] A →ₐ[S] B :=
    { (tensor R S A).lift (algebraMap S B) f comm with
      commutes' := (tensor R S A).lift_algebraMap _ _ _ }
  have hu (a : A) : u (1 ⊗ₜ[R] a) = f a := (tensor R S A).lift_apply _ _ comm a
  have e : u.toLinearMap = ((b.baseChange S).equiv c (Equiv.refl _)).toLinearMap := by
    refine (b.baseChange S).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Basis.baseChange_apply]
    exact (hu _).trans (hc _)
  have bij : Function.Bijective u := by
    change Function.Bijective u.toLinearMap
    rw [e]
    exact ((b.baseChange S).equiv c (Equiv.refl _)).bijective
  exact of_tensorEquiv (AlgEquiv.ofBijective u bij) hu
end Basis
include h in
theorem injective [Module.Free R A] (hi : Function.Injective σ) :
    Function.Injective f := by
  let b := Module.Free.chooseBasis R A
  intro x y e
  apply b.repr.injective
  ext i
  apply hi
  rw [← h.basis_repr, ← h.basis_repr, e]
include h in
theorem surjective (hs : Function.Surjective σ) : Function.Surjective f := by
  intro b
  induction b using h.induction with
  | smul s a =>
    obtain ⟨r,rfl⟩ := hs s
    exact ⟨_, h.smul r a⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_, map_add f x y⟩
public def solHomeomorph [TopologicalSpace K] [IsTopologicalRing K] (g : S →+* K) :
    Sol g B ≃ₜ Sol (g.comp σ) A where
  toEquiv := h.sol g
  continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  continuous_invFun := by
    change Continuous (h.sol g).symm
    refine (Sol.continuous_iff _).mpr fun b => ?_
    induction b using h.induction with
    | smul =>
      simp only [Sol.map_smul, sol_symm_apply]
      exact continuous_const.mul (Sol.continuous_apply _)
    | add _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy
end IsChange
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.BaseChange ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module TensorProduct
variable {k K E : Type} [Field k] [Field K] [Field E]
  {S : Type} [CommRing S]
namespace Line
theorem ext {L M : Line k} (h : L.d = M.d) : L = M := by
  cases L; cases M; cases h; rfl
public structure Change (σ : k →+* K) (L : Line k) (M : Line K) : Prop where
  d : M.d = L.d.map σ
variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}
theorem change (L : Line k) (σ : k →+* K) : Change σ L (L.map σ) := ⟨rfl⟩
namespace Change
theorem id (L : Line k) : Change (RingHom.id k) L L := ⟨by simp⟩
theorem comp (h' : Change τ M N) (h : Change σ L M) : Change (τ.comp σ) L N :=
  ⟨by rw [h'.d, h.d, Polynomial.map_map]⟩
variable (h : Change σ L M)
include h
theorem eq : M = L.map σ := ext h.d
theorem eval₂_d (g : K →+* S) (z : S) : M.d.eval₂ g z = L.d.eval₂ (g.comp σ) z := by
  rw [h.d, eval₂_map]
theorem poles (ι : K →+* ℂ) : M.poles ι = L.poles (ι.comp σ) := by
  ext z
  rw [M.mem_poles, L.mem_poles, h.eval₂_d]
public def sol : Sol ((algebraMap K M.R).comp σ) L.R :=
  L.eval _ M.t (by
    rw [← h.eval₂_d]
    exact M.eval_isUnit ⟨RingHom.id _, fun _ => rfl⟩)
public def hom : L.R →+* M.R := h.sol.toRingHom
@[simp] theorem hom_t : h.hom L.t = M.t := L.eval_t ..
@[simp] theorem hom_base (a : k) : h.hom (algebraMap k L.R a) = algebraMap K M.R (σ a) :=
  h.sol.commutes _
@[simp] theorem hom_poly (p : k[X]) :
    h.hom (algebraMap k[X] L.R p) = algebraMap K[X] M.R (p.map σ) := by
  let y : Sol (algebraMap K M.R) M.R := ⟨RingHom.id _, fun _ => rfl⟩
  change h.sol _ = y (algebraMap K[X] M.R (p.map σ))
  rw [L.sol_poly, M.sol_poly, eval₂_map, show h.sol L.t = M.t from h.hom_t]
  rfl
theorem isChange : IsChange σ h.hom := by
  refine ⟨h.hom_base, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · apply M.sol_ext
    rw [← h.hom_t]
    exact DFunLike.congr_fun e L.t
  · refine ⟨M.eval g (x L.t) (by rw [h.eval₂_d]; exact L.eval_isUnit x), L.sol_ext ?_⟩
    simp [Sol.pre]
theorem injective : Function.Injective h.hom := h.isChange.injective σ.injective
end Change
theorem hom_ext (L : Line k) {f g : L.R →+* S}
    (hb : ∀ r, f (algebraMap k L.R r) = g (algebraMap k L.R r)) (ht : f L.t = g L.t) :
    f = g := by
  have : (⟨f,hb⟩ : Sol (g.comp (algebraMap k L.R)) L.R) = ⟨g, fun _ => rfl⟩ :=
    L.sol_ext ht
  exact congrArg Sol.toRingHom this
theorem Change.hom_id (L : Line k) : (Change.id L).hom = RingHom.id L.R :=
  L.hom_ext (by simp) (by simp)
theorem Change.hom_comp (h' : Change τ M N) (h : Change σ L M) :
    (h'.comp h).hom = h'.hom.comp h.hom :=
  L.hom_ext (by simp) (by simp)
@[simp] theorem poles_map (L : Line k) (σ : k →+* K) (ι : K →+* ℂ) :
    (L.map σ).poles ι = L.poles (ι.comp σ) :=
  (L.change σ).poles ι
@[simp] theorem map_id (L : Line k) : L.map (RingHom.id k) = L := (Change.id L).eq.symm
theorem map_map (L : Line k) (σ : k →+* K) (τ : K →+* E) :
    (L.map σ).map τ = L.map (τ.comp σ) :=
  (((L.map σ).change τ).comp (L.change σ)).eq
end Line
variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}
namespace Cover
public structure Change (σ : k →+* K) (A : Cover L) (B : Cover M) extends A →+* B where
  line : Line.Change σ L M
  isChangeR : IsChange line.hom toRingHom
variable {A : Cover L} {B : Cover M} {C : Cover N}
namespace Change
public instance : FunLike (Change σ A B) A B where
  coe e := e.toRingHom
  coe_injective := by
    rintro ⟨e,_⟩ ⟨f,_⟩ h
    have : e = f := DFunLike.coe_injective h
    cases this; rfl
public instance : RingHomClass (Change σ A B) A B where
  map_zero e := map_zero e.toRingHom
  map_add e := map_add e.toRingHom
  map_one e := map_one e.toRingHom
  map_mul e := map_mul e.toRingHom
theorem ext {e f : Change σ A B} (h : ∀ a, e a = f a) : e = f :=
  DFunLike.ext _ _ h
variable (e : Change σ A B)
@[simp] theorem coe_toRingHom : ⇑e.toRingHom = e := rfl
theorem isChange : IsChange σ e.toRingHom := e.line.isChange.vertical e.isChangeR
@[simp] theorem map_L (r : L.R) :
    e (algebraMap L.R A r) = algebraMap M.R B (e.line.hom r) :=
  e.isChangeR.commutes r
@[simp] theorem map_t : e A.t = B.t := by simp [t]
@[simp] theorem map_base (r : k) : e (algebraMap k A r) = algebraMap K B (σ r) :=
  e.isChange.commutes r
@[simp] theorem map_poly (p : k[X]) :
    e (algebraMap k[X] A p) = algebraMap K[X] B (p.map σ) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, map_L, e.line.hom_poly,
    ← IsScalarTower.algebraMap_apply]
theorem smul (r : k) (a : A) : e (r • a) = σ r • e a := e.isChange.smul r a
theorem smul_L (r : L.R) (a : A) : e (r • a) = e.line.hom r • e a := e.isChangeR.smul r a
theorem injective : Function.Injective e := e.isChange.injective σ.injective
theorem surjective (h : Function.Surjective σ) : Function.Surjective e :=
  e.isChange.surjective h
theorem induction {motive : B → Prop}
    (smul : ∀ s : K, ∀ a : A, motive (s • e a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b :=
  e.isChange.induction smul add b
theorem span_range : Submodule.span K (Set.range e) = ⊤ := e.isChange.span_range
public def basis {ι : Type*} (b : Basis ι L.R A) : Basis ι M.R B := e.isChangeR.basis b
@[simp] theorem basis_apply {ι : Type*} (b : Basis ι L.R A) (i : ι) :
    e.basis b i = e (b i) := e.isChangeR.basis_apply b i
theorem basis_repr {ι : Type*} (b : Basis ι L.R A) (a : A) (i : ι) :
    (e.basis b).repr (e a) i = e.line.hom (b.repr a i) :=
  e.isChangeR.basis_repr b a i
include e in theorem deg : B.deg = A.deg := by
  change finrank M.R B = A.deg
  simpa using finrank_eq_card_basis (e.basis A.basis)
public def pt (ι : K →+* S) : B.Pt ι ≃ A.Pt (ι.comp σ) := e.isChange.sol ι
@[simp] theorem pt_apply (ι : K →+* S) (p : B.Pt ι) (a : A) : e.pt ι p a = p (e a) := rfl
@[simp] theorem pt_symm_apply (ι : K →+* S) (p : A.Pt (ι.comp σ)) (a : A) :
    (e.pt ι).symm p (e a) = p a :=
  e.isChange.sol_symm_apply ι p a
@[simp] theorem z_pt (ι : K →+* S) (p : B.Pt ι) : A.z (e.pt ι p) = B.z p := by simp [z]
@[simp] theorem z_pt_symm (ι : K →+* S) (p : A.Pt (ι.comp σ)) :
    B.z ((e.pt ι).symm p) = A.z p := by
  rw [← e.z_pt, Equiv.apply_symm_apply]
public def fiber (ι : K →+* S) (z : S) : B.Fiber ι z ≃ A.Fiber (ι.comp σ) z :=
  Equiv.subtypeEquiv (e.pt ι) (by simp)
@[simp] theorem fiber_apply (ι : K →+* S) (z : S) (p : B.Fiber ι z) :
    (e.fiber ι z p).val = e.pt ι p.val := rfl
@[simp] theorem fiber_symm_apply (ι : K →+* S) (z : S) (p : A.Fiber (ι.comp σ) z) :
    ((e.fiber ι z).symm p).val = (e.pt ι).symm p.val := rfl
section Homeomorph
variable [TopologicalSpace S] [IsTopologicalRing S] {ι : K →+* S} {ι₀ : k →+* S}
public def homeo (h : ι.comp σ = ι₀) : B.Pt ι ≃ₜ A.Pt ι₀ :=
  (e.isChange.solHomeomorph ι).trans
    { toFun := fun p => p.ofEq h
      invFun := fun p => p.ofEq h.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
      continuous_invFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _ }
@[simp] theorem homeo_apply (h : ι.comp σ = ι₀) (p : B.Pt ι) (a : A) :
    e.homeo h p a = p (e a) := rfl
@[simp] theorem homeo_symm_apply (h : ι.comp σ = ι₀) (p : A.Pt ι₀) (a : A) :
    (e.homeo h).symm p (e a) = p a :=
  DFunLike.congr_fun ((e.homeo h).apply_symm_apply p) _
@[simp] theorem z_homeo (h : ι.comp σ = ι₀) (p : B.Pt ι) :
    A.z (e.homeo h p) = B.z p := by simp [z]
@[simp] theorem z_homeo_symm (h : ι.comp σ = ι₀) (p : A.Pt ι₀) :
    B.z ((e.homeo h).symm p) = A.z p := by
  rw [← e.z_homeo h, Homeomorph.apply_symm_apply]
theorem continuous_pt (ι : K →+* S) : Continuous (e.pt ι) :=
  (e.homeo rfl).continuous
theorem continuous_pt_symm (ι : K →+* S) : Continuous (e.pt ι).symm :=
  (e.homeo rfl).symm.continuous
end Homeomorph
section Tensor
variable [Algebra k K]
public def tensorEquiv (e : Change (algebraMap k K) A B) : K ⊗[k] A ≃ₐ[K] B :=
  e.isChange.tensorEquiv
@[simp] theorem tensorEquiv_tmul (e : Change (algebraMap k K) A B) (x : K) (a : A) :
    e.tensorEquiv (x ⊗ₜ[k] a) = x • e a :=
  e.isChange.tensorEquiv_tmul _ _
end Tensor
public def ofIsChange (h : Line.Change σ L M) (f : A →+* B) (hf : IsChange σ f)
    (ht : f A.t = B.t) : Change σ A B where
  toRingHom := f
  line := h
  isChangeR := by
    refine h.isChange.of_vertical hf ?_
    change ∀ r, (f.comp (algebraMap L.R A)) r = ((algebraMap M.R B).comp h.hom) r
    refine DFunLike.congr_fun (L.hom_ext ?_ ?_)
    · intro r
      simp [← IsScalarTower.algebraMap_apply, hf.commutes]
    · simpa [t] using ht
public def comp (d : Change τ B C) (e : Change σ A B) : Change (τ.comp σ) A C :=
  ofIsChange (d.line.comp e.line) _ (d.isChange.comp e.isChange) (by simp)
@[simp] theorem comp_apply (d : Change τ B C) (e : Change σ A B) (a : A) :
    d.comp e a = d (e a) := rfl
public def ofEquiv {A' : Cover L} (f : A ≃ₐ[L.R] A') : Change (RingHom.id k) A A' where
  toRingHom := f.toAlgHom.toRingHom
  line := Line.Change.id L
  isChangeR := by
    rw [Line.Change.hom_id]
    exact .ofEquiv f
@[simp] theorem ofEquiv_apply {A' : Cover L} (f : A ≃ₐ[L.R] A') (a : A) :
    ofEquiv f a = f a := rfl
public def id (A : Cover L) : Change (RingHom.id k) A A := ofEquiv (AlgEquiv.refl)
@[simp] theorem id_apply (a : A) : id A a = a := rfl
public def ofEq {σ' : k →+* K} (h : σ = σ') : Change σ' A B where
  toRingHom := e.toRingHom
  line := h ▸ e.line
  isChangeR := by subst σ'; exact e.isChangeR
@[simp] theorem ofEq_apply {σ' : k →+* K} (h : σ = σ') (a : A) :
    e.ofEq h a = e a := rfl
variable {A' : Cover L} {B' : Cover M}
theorem hom_ext {f g : B →ₐ[M.R] B'} (h : ∀ a, f (e a) = g (e a)) : f = g := by
  have p : f.toRingHom = g.toRingHom := e.isChangeR.hom_ext (by simp) h
  exact DFunLike.ext _ _ fun _ => by exact DFunLike.congr_fun p _
public def lift (f : A →+* B')
    (hf : ∀ r, f (algebraMap L.R A r) = algebraMap M.R B' (e.line.hom r)) :
    B →ₐ[M.R] B' where
  __ := e.isChangeR.lift (algebraMap M.R B') f hf
  commutes' := e.isChangeR.lift_algebraMap _ _ _
@[simp] theorem lift_apply (f : A →+* B') (hf) (a : A) :
    e.lift f hf (e a) = f a := e.isChangeR.lift_apply _ f hf a
public def hom (e' : Change σ A' B') (f : A →ₐ[L.R] A') : B →ₐ[M.R] B' :=
  e.lift (e'.toRingHom.comp f.toRingHom) (by simp)
@[simp] theorem hom_apply (e' : Change σ A' B') (f : A →ₐ[L.R] A') (a : A) :
    e.hom e' f (e a) = e' (f a) := by simp [hom]
theorem hom_id : e.hom e (AlgHom.id L.R A) = AlgHom.id M.R B :=
  e.hom_ext (by simp)
theorem hom_comp {A'' : Cover L} {B'' : Cover M}
    (e' : Change σ A' B') (e'' : Change σ A'' B'')
    (f : A' →ₐ[L.R] A'') (g : A →ₐ[L.R] A') :
    e.hom e'' (f.comp g) = (e'.hom e'' f).comp (e.hom e' g) :=
  e.hom_ext (by simp)
public def equiv (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') : B ≃ₐ[M.R] B' :=
  AlgEquiv.ofAlgHom (e.hom e' f.toAlgHom) (e'.hom e f.symm.toAlgHom)
    (e'.hom_ext (by simp)) (e.hom_ext (by simp))
@[simp] theorem equiv_apply (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') (a : A) :
    e.equiv e' f (e a) = e' (f a) :=
  e.hom_apply e' f.toAlgHom a
@[simp] theorem equiv_symm (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') :
    (e.equiv e' f).symm = e'.equiv e f.symm := rfl
public def compare (e' : Change σ A B') : B ≃ₐ[M.R] B' := e.equiv e' .refl
@[simp] theorem compare_apply (e' : Change σ A B') (a : A) :
    e.compare e' (e a) = e' a := e.equiv_apply _ _ _
@[simp] theorem compare_symm (e' : Change σ A B') :
    (e.compare e').symm = e'.compare e := rfl
@[simp] theorem pt_pull (e' : Change σ A' B') (f : A →ₐ[L.R] A')
    (ι : K →+* S) (p : B'.Pt ι) :
    e.pt ι (pull (e.hom e' f) p) = pull f (e'.pt ι p) := by
  apply Sol.ext; intro a; simp
@[simp] theorem pt_symm_pull (e' : Change σ A' B') (f : A →ₐ[L.R] A')
    (ι : K →+* S) (p : A'.Pt (ι.comp σ)) :
    (e.pt ι).symm (pull f p) = pull (e.hom e' f) ((e'.pt ι).symm p) := by
  apply (e.pt ι).injective; simp
end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.IsChange
open TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] {f : A →+* B}
theorem finite (h : IsChange σ f) [Module.Finite R A] : Module.Finite S B := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .equiv h.tensorEquiv.toLinearEquiv
theorem etale (h : IsChange σ f) [Algebra.Etale R A] : Algebra.Etale S B := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv
end OAI.NumberTheory.Transcendence.IsChange
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial TensorProduct
variable {k K : Type} [Field k] [Field K]
  {L : Line k} {M : Line K} {σ : k →+* K} (A : Cover L)
section OfChange
variable (h : Line.Change σ L M)
  {B : Type} [CommRing B] [Algebra K B] {f : A →+* B} (hf : IsChange σ f)
public def ofChangeHom : M.R →+* B :=
  h.isChange.lift (algebraMap K B) (f.comp (algebraMap L.R A)) fun r => by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hf.commutes]
theorem ofChangeHom_base (r : K) :
    A.ofChangeHom h hf (algebraMap K M.R r) = algebraMap K B r :=
  h.isChange.lift_algebraMap ..
theorem ofChangeHom_hom (r : L.R) :
    A.ofChangeHom h hf (h.hom r) = f (algebraMap L.R A r) :=
  h.isChange.lift_apply ..
public def ofChange : Cover M := by
  letI := (A.ofChangeHom h hf).toAlgebra
  letI : IsScalarTower K M.R B :=
    .of_algebraMap_eq fun r => (A.ofChangeHom_base h hf r).symm
  have hb : IsChange h.hom f :=
    h.isChange.of_vertical hf (fun r => (A.ofChangeHom_hom h hf r).symm)
  letI := Algebra.compHom B (algebraMap K[X] M.R)
  exact {
    carrier := B
    towerPoly := .of_algebraMap_eq fun _ => rfl
    finite := hb.finite
    etale := hb.etale }
public def ofChangeChange : Change σ A (A.ofChange h hf) :=
  Change.ofIsChange h f hf (by
    change f (algebraMap L.R A L.t) = A.ofChangeHom h hf M.t
    rw [← h.hom_t, ofChangeHom_hom])
end OfChange
section Tensor
variable (K) [Algebra k K]
public def tensor : Cover (L.map (algebraMap k K)) :=
  A.ofChange (L.change (algebraMap k K)) (IsChange.tensor k K A)
public def tensorChange : Change (algebraMap k K) A (A.tensor K) :=
  A.ofChangeChange (L.change _) (IsChange.tensor k K A)
theorem tensorChange_apply (a : A) :
    (A.tensorChange K a : K ⊗[k] A) = 1 ⊗ₜ[k] a := rfl
end Tensor
public def mapTo (h : Line.Change σ L M) : Cover M :=
  letI := σ.toAlgebra
  A.ofChange h (IsChange.tensor k K A)
public def changeTo (h : Line.Change σ L M) : Change σ A (A.mapTo h) :=
  letI := σ.toAlgebra
  A.ofChangeChange h (IsChange.tensor k K A)
public def map (σ : k →+* K) : Cover (L.map σ) := A.mapTo (L.change σ)
public def change (σ : k →+* K) : Change σ A (A.map σ) := A.changeTo (L.change σ)
@[simp] theorem deg_map (σ : k →+* K) : (A.map σ).deg = A.deg := (A.change σ).deg
section Restrict
variable [Algebra k K]
theorem isChange_base (h : Line.Change (algebraMap k K) L M) :
    letI := h.hom.toAlgebra
    IsChange (algebraMap k L.R) (algebraMap K M.R) := by
  let := h.hom.toAlgebra
  refine ⟨fun r => (h.hom_base r).symm, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have : x.toRingHom = y.toRingHom := h.isChange.hom_ext
      (DFunLike.congr_fun e) fun r => (x.commutes r).trans (y.commutes r).symm
    exact Sol.ext fun _ => by exact DFunLike.congr_fun this _
  · exact ⟨⟨h.isChange.lift x.toRingHom g (fun r => (x.commutes r).symm),
       fun r => h.isChange.lift_apply ..⟩, Sol.ext fun a => h.isChange.lift_algebraMap ..⟩
variable [CharZero k] [FiniteDimensional k K]
theorem finite_etale_extension : Algebra.Etale k K := by
  have : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
  have : Algebra.FinitePresentation k K :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}
variable (h : Line.Change (algebraMap k K) L M)
  (B : Cover M)
public def restrict : Cover L := by
  letI := h.hom.toAlgebra
  letI := Algebra.compHom B h.hom
  have : IsScalarTower L.R M.R B := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale k K := finite_etale_extension
  have hb : IsChange (algebraMap k L.R) (algebraMap K M.R) := isChange_base h
  have : Module.Finite L.R M.R := hb.finite
  have : Algebra.Etale L.R M.R := hb.etale
  have : Module.Finite L.R B := .trans M.R _
  have : Algebra.Etale L.R B := .comp _ M.R _
  exact Cover.ofRing L B
theorem restrict_algebraMap (a : k) :
    (algebraMap k (B.restrict h) a : B) = algebraMap K B (algebraMap k K a) := by
  change algebraMap M.R B (h.hom (algebraMap k L.R a)) = _
  rw [h.hom_base, ← IsScalarTower.algebraMap_apply]
theorem restrict_t : ((B.restrict h).t : B) = B.t :=
  congrArg (algebraMap M.R B) h.hom_t
variable {S : Type} [CommRing S] {ι : K →+* S}
public def restrictPt (p : B.Pt ι) : (B.restrict h).Pt (ι.comp (algebraMap k K)) :=
  ⟨p.toRingHom, fun r => by rw [restrict_algebraMap]; exact p.commutes _⟩
theorem restrictPt_apply (p : B.Pt ι) (b : B) : B.restrictPt h p b = p b := rfl
theorem z_restrictPt (p : B.Pt ι) :
    (B.restrict h).z (B.restrictPt h p) = B.z p :=
  congrArg p (B.restrict_t h)
theorem injective_restrictPt : Function.Injective (B.restrictPt h (ι := ι)) :=
  fun _ _ e => Sol.ext fun b => DFunLike.congr_fun e (show B.restrict h from b)
theorem continuous_restrictPt [TopologicalSpace S] :
    Continuous (B.restrictPt h (ι := ι)) :=
  (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
end Restrict
end OAI.NumberTheory.Transcendence.Curves.Cover
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Line.ext_iff : ∀ {k : Type} [inst : Field.{0} k] {L M : OAI.NumberTheory.Transcendence.Curves.Line k}, Eq.{1} L M ↔ Eq.{1} L.d M.d := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.ext; exact _h⟩
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ext_iff : ∀ {k K : Type} [inst : Field.{0} k] [inst_1 : Field.{0} K] {L : OAI.NumberTheory.Transcendence.Curves.Line k} {M : OAI.NumberTheory.Transcendence.Curves.Line K} {σ : RingHom.{0, 0} k K} {A : OAI.NumberTheory.Transcendence.Curves.Cover L} {B : OAI.NumberTheory.Transcendence.Curves.Cover M} {e f : OAI.NumberTheory.Transcendence.Curves.Cover.Change σ A B}, Eq.{1} e f ↔ ∀ (a : A.carrier), Eq.{1} (e a) (f a) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Splitting ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Module Polynomial
variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}
namespace IsChange
variable {f : A →+* B} (h : IsChange σ f)
theorem leftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R A) (a : A) :
    Algebra.leftMulMatrix (h.basis b) (f a) = (Algebra.leftMulMatrix b a).map σ := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, h.basis_apply, ← map_mul,
    h.basis_repr, Algebra.leftMulMatrix_eq_repr_mul]
include h
variable [Module.Free R A] [Module.Finite R A]
theorem trace (a : A) : σ (Algebra.trace R A a) = Algebra.trace S B (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace (h.basis b),
    h.leftMulMatrix]
  simp [Matrix.trace]
theorem charpoly [Module.Free S B] [Module.Finite S B] (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = (Algebra.lmul S B (f a)).charpoly := by
  classical
  let b := Free.chooseBasis R A
  rw [← LinearMap.charpoly_toMatrix _ b,
    ← LinearMap.charpoly_toMatrix _ (h.basis b),
    ← Algebra.leftMulMatrix_apply, ← Algebra.leftMulMatrix_apply,
    h.leftMulMatrix, Matrix.charpoly_map]
end IsChange
namespace Sol
variable {I J : Type}
public def evalMap (x : I → Sol σ A) : A →+* (I → S) :=
  RingHom.pi fun i => (x i).toRingHom
@[simp] theorem evalMap_apply (x : I → Sol σ A) (a : A) (i : I) :
    evalMap x a i = x i a := rfl
public def IsSplitting (x : I → Sol σ A) : Prop := IsChange σ (evalMap x)
namespace IsSplitting
variable {x : I → Sol σ A} (h : IsSplitting x)
theorem isChange (h : IsSplitting x) : IsChange σ (evalMap x) := h
public def basis (b : Basis J R A) : Basis J S (I → S) := h.isChange.basis b
@[simp] theorem basis_apply (b : Basis J R A) (j : J) (i : I) :
    h.basis b j i = x i (b j) := by simp [basis]
theorem of_basis (b : Basis J R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = x i (b j)) : IsSplitting x :=
  IsChange.of_basis b c (by intro; ext; exact Sol.commutes ..) (fun j => funext fun i => (hc j i).symm)
include h in
theorem reindex (e : J ≃ I) : IsSplitting (fun j => x (e j)) := by
  have he := IsChange.ofEquiv (AlgEquiv.piCongrLeft' S (fun _ : I => S) e.symm)
  exact he.comp h.isChange
include h in
theorem injective [Nontrivial S] : Function.Injective x := by
  classical
  intro i j hij
  have H (b : I → S) : b i = b j := by
    induction b using h.isChange.induction with
    | smul => simp [hij]
    | add _ _ h₁ h₂ => simp [h₁,h₂]
  by_contra hne
  simpa [hne] using H (Pi.single j 1)
variable [Fintype I]
theorem leftMulMatrix_pi [DecidableEq I] (a : I → S) :
    Algebra.leftMulMatrix (Pi.basisFun S I) a = Matrix.diagonal a := by
  ext
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [Pi.single_apply, Matrix.diagonal_apply]
theorem iff_isUnit_det [DecidableEq I] (b : Basis I R A) :
    IsSplitting x ↔ IsUnit (Matrix.of fun i j => x i (b j)).det := by
  let v : I → I → S := fun j i => x i (b j)
  let c := Pi.basisFun S I
  have hv : Matrix.of (fun i j => x i (b j)) = c.toMatrix v := by
    ext; simp [c, Basis.toMatrix_apply, v]
  rw [hv]
  change IsSplitting x ↔ IsUnit (c.det v)
  constructor
  · intro h'
    have : v = h'.basis b := by ext; simp [v]
    rw [this]
    exact c.isUnit_det _
  · intro h'
    obtain ⟨hl, hs⟩ := c.is_basis_iff_det.mpr h'
    exact of_basis b (.mk hl hs.ge) (by simp [v])
variable [Module.Free R A] [Module.Finite R A]
include h
theorem trace (a : A) : σ (Algebra.trace R A a) = ∑ i, x i a := by
  classical
  rw [h.isChange.trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  rfl
theorem charpoly (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = ∏ i, (X - C (x i a)) := by
  classical
  rw [h.isChange.charpoly,
    ← LinearMap.charpoly_toMatrix _ (Pi.basisFun S I),
    ← Algebra.leftMulMatrix_apply, leftMulMatrix_pi, Matrix.charpoly_diagonal]
  rfl
theorem card [Nontrivial S] : Fintype.card I = finrank R A := by
  have : Nontrivial R := σ.domain_nontrivial
  simpa using finrank_eq_card_basis (h.basis (Module.finBasis R A))
theorem map [Nontrivial S] {T : Type} [CommRing T] (g : S →+* T) :
    IsSplitting (fun i => (x i).map g) := by
  classical
  have : Nontrivial R := σ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq h.card).symm
  rw [iff_isUnit_det b]
  have u := ((iff_isUnit_det b).mp h).map g
  rw [RingHom.map_det] at u
  exact u
end IsSplitting
theorem linearIndependent (b : Basis J R A) :
    LinearIndependent K (fun x : Sol τ A => (fun j => x (b j))) := by
  let := τ.toAlgebra
  change LinearIndependent K (fun x : Sol (algebraMap R K) A => (fun j => x (b j)))
  let f : (A →ₗ[R] K) →ₗ[K] J → K := ⟨⟨fun u j => u (b j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hf : Function.Injective f := fun _ _ e => b.ext (congrFun e)
  exact ((linearIndependent_algHom_toLinearMap R A K).map' f
    (LinearMap.ker_eq_bot.mpr hf)).comp equivAlgHom equivAlgHom.injective
section Field
variable [Module.Free R A] [Module.Finite R A]
theorem finite (τ : R →+* K) : Finite (Sol τ A) :=
  (linearIndependent (Free.chooseBasis R A)).finite
theorem card_le (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) ≤ finrank R A := by
  have : Nontrivial R := τ.domain_nontrivial
  simpa using (linearIndependent (τ := τ) (Module.finBasis R A)).fintype_card_le_finrank
namespace IsSplitting
variable {x : I → Sol τ A} [Fintype I]
theorem of_injective (hi : Function.Injective x) (hc : Fintype.card I = finrank R A) :
    IsSplitting x := by
  classical
  have : Nontrivial R := τ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq hc).symm
  rw [iff_isUnit_det b, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (linearIndependent b).comp x hi
theorem bijective (h : IsSplitting x) : Function.Bijective x := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective)
      (h.card.symm ▸ card_le τ)⟩
theorem card_sol (h : IsSplitting x) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A :=
  (Fintype.card_congr (Equiv.ofBijective x h.bijective).symm).trans h.card
end IsSplitting
open TensorProduct
theorem card_of_finiteSplit [Algebra R K] [Algebra.IsFiniteSplit K (K ⊗[R] A)]
    [Fintype (Sol (algebraMap R K) A)] :
    Fintype.card (Sol (algebraMap R K) A) = finrank R A := by
  obtain ⟨n,⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[R] A)
  have h := (IsChange.ofEquiv e).comp (IsChange.tensor R K A)
  let f := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let x (i : Fin n) : Sol (algebraMap R K) A :=
    ⟨(Pi.evalRingHom (fun _ => K) i).comp f, fun r => congrFun (h.commutes r) i⟩
  have : IsSplitting x := h
  exact this.card_sol
variable [Algebra.Etale R A] [IsAlgClosed K]
theorem card (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A := by
  let := τ.toAlgebra
  change Fintype.card (Sol (algebraMap R K) A) = _
  exact card_of_finiteSplit
theorem isSplitting (τ : R →+* K) : IsSplitting (fun x : Sol τ A => x) := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact .of_injective (fun _ _ h => h) (card τ)
theorem exists_isSplitting [Fintype I] (b : Basis I R A) (τ : R →+* K) :
    ∃ x : I → Sol τ A, IsSplitting x := by
  have : Nontrivial R := τ.domain_nontrivial
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact ⟨_, (isSplitting τ).reindex (Fintype.equivOfCardEq
    (by rw [card τ, finrank_eq_card_basis b]))⟩
end Field
end Sol
open scoped Matrix
variable {I J : Type}
theorem Sol.IsSplitting.discr [Fintype I] [DecidableEq I]
    [Module.Free R A] [Module.Finite R A]
    {x : I → Sol σ A} (h : Sol.IsSplitting x) (v : I → A) :
    σ (Algebra.discr R v) = (Matrix.of fun i j => x i (v j)).det ^ 2 := by
  rw [Algebra.discr_def, RingHom.map_det, sq]
  let M := Matrix.of fun i j => x i (v j)
  have : σ.mapMatrix (Algebra.traceMatrix R v) = Mᵀ * M := by
    ext i j
    change σ (Algebra.traceMatrix R v i j) = _
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h.trace, Matrix.mul_apply, M]
  rw [this, Matrix.det_mul, Matrix.det_transpose]
namespace EtaleTrace
theorem isUnit_of_map_ne_zero (r : R)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (τ : R →+* K), τ r ≠ 0) :
    IsUnit r := by
  by_contra hn
  obtain ⟨m,hm,le⟩ :=
    Ideal.exists_le_maximal (Ideal.span {r}) (mt Ideal.span_singleton_eq_top.mp hn)
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  apply h K ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m))
  have : Ideal.Quotient.mk m r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span rfl))
  simp [this]
theorem isUnit_discr [Algebra.Etale R A] [Fintype I] [DecidableEq I] (b : Basis I R A) :
    IsUnit (Algebra.discr R b) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  refine isUnit_of_map_ne_zero _ fun K _ _ τ => ?_
  obtain ⟨x,h⟩ := Sol.exists_isSplitting b τ
  rw [h.discr]
  exact ((Sol.IsSplitting.iff_isUnit_det b).mp h).pow 2 |>.ne_zero
public def Dual (b c : Basis I R A) : Prop :=
  ∀ a i, Algebra.trace R A (a * c i) = b.repr a i
theorem dual_iff [DecidableEq I] (b c : Basis I R A) :
    Dual b c ↔ ∀ i j, Algebra.trace R A (b i * c j) = if i = j then 1 else 0 := by
  constructor
  · intro h i j; rw [h (b i) j, Basis.repr_self, Finsupp.single_apply]
  · intro h a i
    have H : Algebra.traceForm R A (c i) = b.coord i := by
      refine b.ext fun j => ?_
      rw [Algebra.traceForm_apply, mul_comm, h]
      simp [Finsupp.single_apply]
    rw [mul_comm, ← Algebra.traceForm_apply, H]
    rfl
theorem exists_dual_of_discr [Fintype I] [DecidableEq I]
    (b : Basis I R A) (h : IsUnit (Algebra.discr R b)) :
    ∃ c : Basis I R A, Dual b c := by
  have hM : IsUnit (LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A)).det := by
    have eq : LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A) =
        Algebra.traceMatrix R b := by
      ext i j
      rw [LinearMap.toMatrix_apply, Algebra.traceMatrix_apply]
      simp [Algebra.traceForm_apply, mul_comm]
    rw [eq, ← Algebra.discr_def]
    exact h
  let e := LinearEquiv.ofIsUnitDet hM
  refine ⟨b.dualBasis.map e.symm, fun a i => ?_⟩
  rw [mul_comm, ← Algebra.traceForm_apply, Basis.map_apply]
  change e _ a = _
  rw [LinearEquiv.apply_symm_apply]
  simp
theorem exists_dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    ∃ c : Basis I R A, Dual b c := by
  classical
  let := Fintype.ofFinite I
  exact exists_dual_of_discr b (isUnit_discr b)
public def dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) : Basis I R A :=
  (exists_dual b).choose
theorem dual_spec [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    Dual b (dual b) :=
  (exists_dual b).choose_spec
namespace Dual
variable {b c : Basis I R A} (d : Dual b c)
include d
theorem symm : Dual c b := by
  classical
  rw [dual_iff] at *
  intro i j
  rw [mul_comm, d, eq_comm (a := j)]
theorem trace (a : A) (i : I) : Algebra.trace R A (a * c i) = b.repr a i := d _ _
theorem ext {a a' : A} (h : ∀ y, Algebra.trace R A (a * y) = Algebra.trace R A (a' * y)) :
    a = a' :=
  b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace, ← d.trace]; exact h _
theorem unique {c' : Basis I R A} (d' : Dual b c') : c = c' := by
  ext i
  exact d.ext fun y => by rw [mul_comm, d.trace, mul_comm, d'.trace]
theorem transpose (a : A) (i j : I) :
    b.repr (a * b i) j = c.repr (a * c j) i := by
  rw [← d.trace, ← d.symm.trace, mul_right_comm]
theorem change {f : A →+* B} (h : IsChange σ f) [Finite I] :
    Dual (h.basis b) (h.basis c) := by
  classical
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [dual_iff] at *
  intro i j
  rw [h.basis_apply, h.basis_apply, ← map_mul, ← h.trace, d]
  split <;> simp
variable [Fintype I]
theorem sum_mul : ∑ i, b i * c i = 1 := by
  classical
  refine d.ext fun y => ?_
  rw [one_mul]
  conv_lhs =>
    rw [Finset.sum_mul, map_sum]
    arg 2; ext i
    rw [mul_comm, ← mul_assoc, d.trace]
  rw [Algebra.trace_eq_matrix_trace b y]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]
theorem casimir {V : Type} [AddCommMonoid V] [Module R V]
    (f : A →ₗ[R] A →ₗ[R] V) (a : A) :
    ∑ i, f (a * b i) (c i) = ∑ i, f (b i) (a * c i) := by
  conv_lhs =>
    arg 2; ext i
    rw [← b.sum_repr (a * b i)]
  conv_rhs =>
    arg 2; ext i
    rw [← c.sum_repr (a * c i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, d.transpose]
  rw [Finset.sum_comm]
open KaehlerDifferential
theorem D_zero (a : A) : D R A a = 0 := by
  let f : A →ₗ[R] A →ₗ[R] Ω[A⁄R] := LinearMap.mk₂ R (fun x y => x • D R A y)
    (fun _ _ _ => add_smul ..)
    (fun _ _ _ => smul_assoc ..)
    (fun _ _ _ => by simp [smul_add])
    (fun _ _ _ => by rw [Derivation.map_smul, smul_comm])
  have e : ∑ i, (a * b i) • D R A (c i) = ∑ i, b i • D R A (a * c i) :=
    d.casimir f a
  simp only [Derivation.leibniz, smul_add, Finset.sum_add_distrib, ← mul_smul,
    mul_comm (b _) a, ← Finset.sum_smul, d.sum_mul, one_smul] at e
  exact (add_eq_left.mp e.symm)
theorem unramified : Algebra.FormallyUnramified R A := by
  rw [Algebra.formallyUnramified_iff]
  have H (x : Ω[A⁄R]) : x = 0 := by
    have : Submodule.span A (Set.range (D R A)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨a,rfl⟩
      exact d.D_zero a
    rw [span_range_derivation] at this
    exact this (Submodule.mem_top (x := x))
  exact ⟨fun x y => (H x).trans (H y).symm⟩
theorem etale : Algebra.Etale R A := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have := d.unramified
  have : Module.FinitePresentation R A := Module.finitePresentation_of_projective _ _
  have := Algebra.FinitePresentation.of_finitePresentation (R := R) (S := A)
  exact .of_formallyUnramified_of_flat
theorem eq_mul (x y : Sol σ A) (a : A) :
    (∑ i, x (b i) * y (c i)) * x a = (∑ i, x (b i) * y (c i)) * y a := by
  let := σ.toAlgebra
  let f : A →ₗ[R] A →ₗ[R] S := LinearMap.mk₂ R (fun a b => x a * y b)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by rw [Sol.map_smul, mul_assoc, Algebra.smul_def]; rfl)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by rw [Sol.map_smul, mul_left_comm, Algebra.smul_def]; rfl)
  have e : ∑ i, x (a * b i) * y (c i) = ∑ i, x (b i) * y (a * c i) := d.casimir f a
  simpa only [Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc, mul_comm, mul_left_comm] using e
theorem dot_self (x : Sol σ A) : ∑ i, x (b i) * x (c i) = 1 := by
  simp only [← map_mul, ← map_sum, d.sum_mul, map_one]
theorem idempotent (x y : Sol σ A) : IsIdempotentElem (∑ i, x (b i) * y (c i)) := by
  unfold IsIdempotentElem
  conv_lhs =>
    rw [Finset.mul_sum]
    arg 2; ext i
    rw [← mul_assoc, d.eq_mul x y (b i), mul_assoc]
  rw [← Finset.mul_sum, d.dot_self, mul_one]
theorem dot_zero [IsDomain S] {x y : Sol σ A} (h : x ≠ y) :
    ∑ i, x (b i) * y (c i) = 0 :=
  by_contra fun hn => h (Sol.ext fun a => mul_left_cancel₀ hn (d.eq_mul x y a))
end Dual
theorem etale_iff_discr [Fintype I] [DecidableEq I] (b : Basis I R A) :
    Algebra.Etale R A ↔ IsUnit (Algebra.discr R b) := by
  constructor
  · intro h
    exact isUnit_discr b
  · intro h
    obtain ⟨_,hd⟩ := exists_dual_of_discr b h
    exact hd.etale
end EtaleTrace
namespace Sol.IsSplitting
variable [Fintype I] {x : I → Sol σ A} (h : Sol.IsSplitting x)
  {b c : Basis J R A} (d : EtaleTrace.Dual b c)
include h d
theorem repr (v : I → S) (j : J) [Finite J] :
    (h.basis b).repr v j = ∑ i, v i * x i (c j) := by
  classical
  rw [basis,
    ← (d.change h.isChange).trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  simp [Pi.mul_apply, evalMap_apply]
theorem coord [DecidableEq J] [Finite J] (j j' : J) :
    ∑ i, x i (b j) * x i (c j') = if j = j' then 1 else 0 := by
  simp only [← h.basis_apply b]
  rw [← h.repr d, Basis.repr_self, Finsupp.single_apply]
theorem dot [DecidableEq I] [Fintype J] (i i' : I) :
    ∑ j, x i (b j) * x i' (c j) = if i = i' then 1 else 0 := by
  have e := congrFun ((h.basis b).sum_repr (Pi.single i' 1)) i
  simp [Finset.sum_apply, h.repr d, Pi.single_apply] at e
  simpa only [mul_comm] using e
theorem matrix_mul [DecidableEq I] [Fintype J] :
    (Matrix.of fun i j => x i (b j)) * (Matrix.of fun j i => x i (c j)) = 1 := by
  ext i i'
  simp [Matrix.mul_apply, h.dot d, Matrix.one_apply]
theorem mul_matrix [DecidableEq J] [Finite J] :
    (Matrix.of fun j i => x i (c j)) * (Matrix.of fun i j => x i (b j)) = 1 := by
  ext j j'
  simp [Matrix.mul_apply, h.coord d.symm, Matrix.one_apply]
end Sol.IsSplitting
variable [Module.Free R A] [Module.Finite R A]
theorem IsChange.norm {f : A →+* B} (h : IsChange σ f) (a : A) :
    σ (Algebra.norm R a) = Algebra.norm S (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det (h.basis b),
    h.leftMulMatrix, RingHom.map_det]
  rfl
namespace Sol.IsSplitting
variable {x : I → Sol σ A} (h : Sol.IsSplitting x)
include h
theorem norm [Fintype I] (a : A) : σ (Algebra.norm R a) = ∏ i, x i a := by
  classical
  rw [h.isChange.norm, Algebra.norm_eq_matrix_det (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.det_diagonal]
  rfl
theorem idempotent_zero [IsDomain R] [Nontrivial S] {a : A}
    (ha : IsIdempotentElem a) (hx : ∀ i, x i a = 0) : a = 0 := by
  have hn : σ (Algebra.norm R (1 - a)) = 1 := by
    have : evalMap x (1 - a) = 1 := by ext; rw [evalMap_apply]; simp [hx]
    rw [h.isChange.norm, this, map_one]
  have hn' : Algebra.norm R (1 - a) ≠ 0 :=
    fun e => zero_ne_one (by rwa [e, map_zero] at hn)
  rw [Algebra.norm_apply, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_ne_iff, LinearMap.ker_eq_bot] at hn'
  apply hn'
  change (1 - a)*a = (1 - a)*0
  simp [sub_mul, ha.eq]
end Sol.IsSplitting
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Module Polynomial
variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}
public def charpoly (a : A) : L.R[X] := (Algebra.lmul L.R A a).charpoly
public def traceDual (b : Basis J L.R A) : Basis J L.R A :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual b
theorem dual (b : Basis J L.R A) : EtaleTrace.Dual b (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual_spec b
theorem trace_traceDual (b : Basis J L.R A) (a : A) (i : J) :
    Algebra.trace L.R A (a * A.traceDual b i) = b.repr a i :=
  A.dual b a i
theorem fiber_algebraMap (p : A.Fiber ι z) (hz : IsUnit (L.d.eval₂ ι z)) (r : L.R) :
    p.val (algebraMap L.R A r) = L.eval ι z hz r :=
  (A.fiberEquiv _ hz p).commutes _
public structure IsSplitting (x : I → A.Fiber ι z) : Prop where
  good : IsUnit (L.d.eval₂ ι z)
  sol : Sol.IsSplitting (fun i => A.fiberEquiv z good (x i))
variable {A}
namespace IsSplitting
variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)
public def basis (b : Basis J L.R A) : Basis J S (I → S) := h.sol.basis b
@[simp] theorem basis_apply (b : Basis J L.R A) (j : J) (i : I) :
    h.basis b j i = (x i).val (b j) := h.sol.basis_apply ..
theorem of_basis (hz : IsUnit (L.d.eval₂ ι z))
    (b : Basis J L.R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = (x i).val (b j)) : A.IsSplitting x :=
  ⟨hz,.of_basis b c hc⟩
theorem iff_isUnit_det [Fintype I] [DecidableEq I] (b : Basis I L.R A)
    (hz : IsUnit (L.d.eval₂ ι z)) :
    A.IsSplitting x ↔ IsUnit (Matrix.of fun i j => (x i).val (b j)).det :=
  ⟨fun h => (Sol.IsSplitting.iff_isUnit_det b).mp h.sol,
    fun hm => ⟨hz,(Sol.IsSplitting.iff_isUnit_det b).mpr hm⟩⟩
include h
theorem reindex (e : J ≃ I) : A.IsSplitting (fun j => x (e j)) :=
  ⟨h.good,h.sol.reindex e⟩
theorem injective [Nontrivial S] : Function.Injective x :=
  fun _ _ e => h.sol.injective (congrArg _ e)
theorem idempotent_zero [Nontrivial S] {a : A}
    (ha : IsIdempotentElem a) (hx : ∀ i, (x i).val a = 0) : a = 0 :=
  h.sol.idempotent_zero ha hx
variable [Fintype I]
theorem card [Nontrivial S] : Fintype.card I = A.deg := h.sol.card
theorem trace (a : A) :
    L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i, (x i).val a :=
  h.sol.trace a
theorem charpoly (a : A) :
    (A.charpoly a).map (L.eval ι z h.good).toRingHom = ∏ i, (X - C ((x i).val a)) :=
  h.sol.charpoly a
theorem norm (a : A) :
    L.eval ι z h.good (Algebra.norm L.R a) = ∏ i, (x i).val a :=
  h.sol.norm a
theorem basis_repr (b : Basis J L.R A) (v : I → S) (j : J) :
    (h.basis b).repr v j = ∑ i, v i * (x i).val (A.traceDual b j) :=
  letI := Module.Finite.finite_basis b
  h.sol.repr (A.dual b) _ _
theorem coord [DecidableEq J] (b : Basis J L.R A) (j j' : J) :
    ∑ i, (x i).val (b j) * (x i).val (A.traceDual b j') =
      if j = j' then 1 else 0 :=
  letI := Module.Finite.finite_basis b
  h.sol.coord (A.dual b) _ _
theorem dot [DecidableEq I] [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, (x i).val (b j) * (x i').val (A.traceDual b j) =
      if i = i' then 1 else 0 :=
  h.sol.dot (A.dual b) i i'
theorem matrix_mul [DecidableEq I] [Fintype J] (b : Basis J L.R A) :
    (Matrix.of fun i j => (x i).val (b j)) * (Matrix.of fun j i => (x i).val (A.traceDual b j)) = 1 :=
  h.sol.matrix_mul (A.dual b)
theorem mul_matrix [DecidableEq J] (b : Basis J L.R A) :
    (Matrix.of fun j i => (x i).val (A.traceDual b j)) * (Matrix.of fun i j => (x i).val (b j)) = 1 :=
  letI := Module.Finite.finite_basis b
  h.sol.mul_matrix (A.dual b)
theorem map [Nontrivial S] {T : Type} [CommRing T] {ι' : k →+* T} {w : T}
    (g : S →+* T) (y : I → A.Fiber ι' w)
    (hw : IsUnit (L.d.eval₂ ι' w))
    (hy : ∀ i a, (y i).val a = g ((x i).val a)) : A.IsSplitting y := by
  let h' := h.sol.map g
  exact of_basis hw A.basis (h'.basis A.basis) fun j i => by
    rw [hy]
    exact h'.basis_apply _ _ _
end IsSplitting
section Field
variable (A) (τ : k →+* K) (z : K)
theorem finite_fiber : Finite (A.Fiber τ z) := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => infer_instance
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    exact @Finite.of_equiv _ _ (Sol.finite _) e.symm
public instance : Fintype (A.Fiber τ z) :=
  letI := A.finite_fiber τ z
  Fintype.ofFinite _
theorem card_fiber_le : Fintype.card (A.Fiber τ z) ≤ A.deg := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => simp
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    let := Fintype.ofEquiv _ e
    rw [Fintype.card_congr e]
    exact Sol.card_le _
variable {A τ z}
theorem IsSplitting.of_injective [Fintype I] {x : I → A.Fiber τ z}
    (hz : L.d.eval₂ τ z ≠ 0)
    (hi : Function.Injective x) (hc : Fintype.card I = A.deg) :
    A.IsSplitting x :=
  ⟨hz.isUnit, .of_injective ((A.fiberEquiv z hz.isUnit).injective.comp hi) hc⟩
theorem IsSplitting.bijective [Fintype I] {x : I → A.Fiber τ z}
    (h : A.IsSplitting x) : Function.Bijective x := by
  refine (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective) ?_⟩
  rw [h.card]; exact A.card_fiber_le ..
theorem isSplitting_of_card (hz : L.d.eval₂ τ z ≠ 0)
    (hc : Fintype.card (A.Fiber τ z) = A.deg) :
    A.IsSplitting (fun p : A.Fiber τ z => p) :=
  .of_injective hz (fun _ _ h => h) hc
variable (A) [IsAlgClosed K]
theorem card_fiber (hz : L.d.eval₂ τ z ≠ 0) : Fintype.card (A.Fiber τ z) = A.deg := by
  let e := A.fiberEquiv _ hz.isUnit
  let := Fintype.ofEquiv _ e
  rw [Fintype.card_congr e]
  exact Sol.card _
theorem isSplitting (hz : L.d.eval₂ τ z ≠ 0) : A.IsSplitting (fun p : A.Fiber τ z => p) :=
  isSplitting_of_card hz (A.card_fiber hz)
end Field
namespace Change
variable {σ : k →+* K} {M : Line K} {B : Cover M} (e : Change σ A B)
theorem charpoly (a : A) :
    B.charpoly (e a) = (A.charpoly a).map e.line.hom :=
  (e.isChangeR.charpoly a).symm
theorem trace (a : A) :
    Algebra.trace M.R B (e a) = e.line.hom (Algebra.trace L.R A a) :=
  (e.isChangeR.trace a).symm
theorem traceDual (b : Basis J L.R A) :
    B.traceDual (e.basis b) = e.basis (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  (B.dual _).unique ((A.dual b).change e.isChangeR)
theorem isSplitting_iff {τ : K →+* S} (x : I → B.Fiber τ z) :
    A.IsSplitting (fun i => e.fiber τ z (x i)) ↔ B.IsSplitting x := by
  constructor
  · intro h
    refine .of_basis (by rw [e.line.eval₂_d]; exact h.good)
      (e.basis A.basis) (h.basis A.basis) (by simp)
  · intro h
    refine .of_basis (by rw [← e.line.eval₂_d]; exact h.good)
      A.basis (h.basis (e.basis A.basis)) (by simp)
end Change
variable (A)
theorem monic_charpoly (a : A) : (A.charpoly a).Monic :=
  LinearMap.charpoly_monic _
theorem aeval_charpoly (a : A) : aeval a (A.charpoly a) = 0 := by
  have h : Algebra.lmul L.R A (aeval a (A.charpoly a)) = 0 := by
    rw [← aeval_algHom_apply]
    exact LinearMap.aeval_self_charpoly _
  simpa using DFunLike.congr_fun h 1
@[simp] theorem natDegree_charpoly (a : A) : (A.charpoly a).natDegree = A.deg :=
  LinearMap.charpoly_natDegree _
theorem eval₂_charpoly (p : A.Pt ι) (a : A) :
    (A.charpoly a).eval₂ (A.res p).toRingHom (p a) = 0 := by
  have := congrArg p.toRingHom (A.aeval_charpoly a)
  rw [aeval_def, hom_eval₂, map_zero] at this
  exact this
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
variable {k K : Type} [Field k] [Field K]
  {L : Line k} {U : Set K}
theorem Line.zero_of_eval (L : Line k) (τ : k →+* K) {a : L.R}
    (hU : U.Infinite)
    (h : ∀ z ∈ U, ∀ hz, L.eval τ z hz a = 0) : a = 0 := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d a
  have H : (f * L.d).map τ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro z hz
    rw [Set.mem_ofPred, IsRoot, eval_map, eval₂_mul]
    by_cases he : L.d.eval₂ τ z = 0
    · rw [he, mul_zero]
    have u := congrArg (L.eval τ z (Ne.isUnit he)) hf
    rw [map_mul, h z hz, zero_mul, L.sol_poly, L.eval_t] at u
    rw [← u, zero_mul]
  have : f = 0 := by simpa [L.ne] using H
  rw [this, map_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right (L.d_unit.pow _).ne_zero
namespace Cover
variable (A : Cover L) (τ : k →+* K) [IsAlgClosed K]
theorem eq_of_eval (hU : U.Infinite) {a b : A}
    (h : ∀ p : A.Pt τ, A.z p ∈ U → p a = p b) : a = b := by
  refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
    (L.zero_of_eval τ hU (fun z hz hu => ?_))
  rw [map_sub, (A.isSplitting hu.ne_zero).trace, (A.isSplitting hu.ne_zero).trace,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_mul, map_mul, h p.val (p.property.symm ▸ hz)]
theorem pt_ext {a b : A} (h : ∀ p : A.Pt τ, p a = p b) : a = b :=
  A.eq_of_eval τ Set.infinite_univ (fun p _ => h p)
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.RET ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k}
public def proj (A : Cover L) (ι : k →+* ℂ) (p : A.Pt ι) : U (L.poles ι) :=
  ⟨A.z p, A.z_notMem_poles p⟩
section
variable (A : Cover L) (ι : k →+* ℂ)
@[simp] theorem coe_proj (p : A.Pt ι) : (A.proj ι p : ℂ) = A.z p := rfl
theorem continuous_proj : Continuous (A.proj ι) :=
  Continuous.subtype_mk (A.continuous_z ι) _
public def projFiber (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}) ≃ A.Fiber ι x.val :=
  Equiv.subtypeEquiv (Equiv.refl _) fun _ => Subtype.ext_iff
theorem finite_fiber_proj (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (A.projFiber ι x).symm)
theorem card_fiber_proj (x : U (L.poles ι)) :
    Nat.card (A.proj ι ⁻¹' {x}) = A.deg := by
  rw [Nat.card_congr (A.projFiber ι x), Nat.card_eq_fintype_card]
  exact A.card_fiber (mt (L.mem_poles ..).mpr x.property)
theorem surjective_proj (h : 0 < A.deg) : Function.Surjective (A.proj ι) := by
  intro x
  rw [← A.card_fiber_proj ι x] at h
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp h).1
variable {A ι}
variable {B : Cover L}
@[simp] theorem proj_pull (f : A →ₐ[L.R] B) (p : B.Pt ι) :
    A.proj ι (pull f p) = B.proj ι p :=
  Subtype.ext (z_pull f p)
theorem pull_injective (ι : k →+* ℂ) :
    Function.Injective (fun f : A →ₐ[L.R] B => pull f (ι := ι)) := by
  intro f g e
  exact DFunLike.ext _ _ fun a => B.pt_ext ι fun p =>
    DFunLike.congr_fun (congrFun e p) a
end
public class Clopen : Prop where
  exists_idempotent {k : Type} [Field k] [IsAlgClosed k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) (S : Set (A.Pt ι)) (h : IsClopen S) :
    ∃ a : A, IsIdempotentElem a ∧ ∀ p : A.Pt ι, p a = 1 ↔ p ∈ S
public class RET : Prop where
  full {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A B : Cover L}
    {ι : k →+* ℂ}
    (g : B.Pt ι → A.Pt ι) (hc : Continuous g) (hg : ∀ p, A.z (g p) = B.z p) :
    ∃! f : A →ₐ[L.R] B, pull f = g
  ess_surj_finite {k : Type} [Field k] [Algebra k ℂ]
    (L : Line k) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles (algebraMap k ℂ))) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ K : IntermediateField k ℂ, FiniteDimensional k K ∧
    ∃ A : Cover (L.map (algebraMap k K)), ∃ e : X ≃ₜ A.Pt (algebraMap K ℂ),
      ∀ x, A.z (e x) = p x
namespace RET
variable [RET]
theorem ess_surj [IsAlgClosed k]
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ e : X ≃ₜ A.Pt ι, ∀ x, A.proj ι (e x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  let f : K →ₐ[k] k := IsAlgClosed.lift
  have hι : ι.comp f.toRingHom = algebraMap K ℂ := by
    apply DFunLike.ext
    intro x
    have : algebraMap k K (f x) = x := f.injective (f.commutes _)
    exact congrArg (algebraMap K ℂ) this
  have hL : Line.Change f.toRingHom (L.map (algebraMap k K)) L :=
    ⟨by simp [Line.map, Polynomial.map_map]⟩
  exact ⟨_, e.trans ((A.changeTo hL).homeo hι).symm,
    fun x => Subtype.ext (((A.changeTo hL).z_homeo_symm hι _).trans (he x))⟩
theorem cofinal
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ f : X → A.Pt ι, Continuous f ∧ Function.Injective f ∧
      ∀ x, A.proj ι (f x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  have : CharZero k := ι.charZero
  let hL := L.change (algebraMap k K)
  exact ⟨A.restrict hL, A.restrictPt hL (ι := algebraMap K ℂ) ∘ e,
    (A.continuous_restrictPt hL).comp e.continuous,
    (A.injective_restrictPt hL).comp e.injective,
    fun x => Subtype.ext ((A.z_restrictPt hL _).trans (he x))⟩
end RET
section
variable {A B C : Cover L} {ι : k →+* ℂ}
private theorem pull_id (p : A.Pt ι) : pull (AlgHom.id L.R A) p = p := rfl
private theorem pull_comp (f : B →ₐ[L.R] C) (g : A →ₐ[L.R] B) (p : C.Pt ι) :
    pull (f.comp g) p = pull g (pull f p) := rfl
theorem exists_equiv_of_full (e : B.Pt ι ≃ₜ A.Pt ι)
    (hz : ∀ p, A.z (e p) = B.z p)
    (full : ∀ {A B : Cover L} (g : B.Pt ι → A.Pt ι), Continuous g →
      (∀ p, A.z (g p) = B.z p) → ∃ f : A →ₐ[L.R] B, pull f = g) :
    ∃ f : A ≃ₐ[L.R] B, pull f.toAlgHom = e := by
  obtain ⟨f,hf⟩ := full e e.continuous hz
  obtain ⟨g,hg⟩ := full e.symm e.symm.continuous (fun p => by rw [← hz, e.apply_symm_apply])
  exact ⟨AlgEquiv.ofAlgHom f g
    (pull_injective ι (by funext p; simp [pull_comp,pull_id,hg,hf]))
    (pull_injective ι (by funext p; simp [pull_comp,pull_id,hg,hf])), hf⟩
theorem RET.exists_equiv [RET] [IsAlgClosed k] (e : B.Pt ι ≃ₜ A.Pt ι)
    (hz : ∀ p, A.z (e p) = B.z p) : ∃ f : A ≃ₐ[L.R] B, pull f.toAlgHom = e :=
  exists_equiv_of_full e hz fun g hc hg => (RET.full g hc hg).exists
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Immersion ===
section
section
noncomputable section
open Filter Topology Function
namespace OAI.NumberTheory.Transcendence.Analytic
variable {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
public structure HolImmersionAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_retract : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id
public def HolImmersion (f : X → Y) : Prop :=
  ∀ x, HolImmersionAt f x
public structure HolEmbedding (f : X → Y) : Prop where
  holImmersion : HolImmersion f
  isEmbedding : IsEmbedding f
public structure HolIsoAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_inverse : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id
variable {f f' : X → Y} {g : Y → Z} {x : X} {y : Y} {z : Z}
private theorem regAt_prodMap {p : Z → W} {k : Reg} (hf : OAI.NumberTheory.Transcendence.Analytic.RegAt k f x) (hp : OAI.NumberTheory.Transcendence.Analytic.RegAt k p z) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (Prod.map f p) (x,z) :=
  (hf.comp regAt_fst).prodMk (hp.comp regAt_snd)
namespace HolImmersionAt
theorem of_comp (hg : HolAt g (f x)) (hf : HolAt f x)
    (h : HolImmersionAt (g ∘ f) x) : HolImmersionAt f x :=
  ⟨hf, let ⟨_,hr,e⟩ := h.exists_retract; ⟨_,hr.comp (f := g) hg,e⟩⟩
protected theorem id : HolImmersionAt id x := ⟨regAt_id,_,regAt_id,.rfl⟩
theorem congr (h : HolImmersionAt f x) (e : f =ᶠ[𝓝 x] f') : HolImmersionAt f' x :=
  ⟨h.holAt.congr e, let ⟨r,hr,he⟩ := h.exists_retract
                    ⟨r,e.self_of_nhds ▸ hr,(e.symm.fun_comp r).trans he⟩⟩
theorem comp (hg : HolImmersionAt g (f x)) (hf : HolImmersionAt f x) :
    HolImmersionAt (g ∘ f) x := by
  obtain ⟨r,hr,er⟩ := hf.exists_retract
  obtain ⟨s,hs,es⟩ := hg.exists_retract
  refine ⟨hg.holAt.comp hf.holAt, r ∘ s, OAI.NumberTheory.Transcendence.Analytic.RegAt.comp ?_ hs,
    ((es.comp_tendsto hf.holAt.continuousAt).fun_comp r).trans er⟩
  rwa [show s ((g ∘ f) x) = _ from es.self_of_nhds]
theorem eventually (h : HolImmersionAt f x) : ∀ᶠ u in 𝓝 x, HolImmersionAt f u := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  filter_upwards [h.holAt.eventually, h.holAt.continuousAt.tendsto.eventually hr.eventually,
    eventually_eventually_nhds.mpr e] with _ h k e
  exact ⟨h,r,k,e⟩
theorem injOn (h : HolImmersionAt f x) : ∃ s ∈ 𝓝 x, Set.InjOn f s :=
  let ⟨r,_,e⟩ := h.exists_retract
  ⟨_,e,fun _ hx _ hy hxy => hx.symm.trans ((congrArg r hxy).trans hy)⟩
theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolImmersionAt f (p z))
    (hp : ContinuousAt p z) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (f ∘ p) z ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k p z := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  exact ⟨fun h' => (hr.of_holAt.comp (f := f ∘ p) h').congr (e.comp_tendsto hp),
    fun h' => h.holAt.of_holAt.comp h'⟩
theorem prodMk (h : HolImmersionAt f x) {p : X → Z} (hp : HolAt p x) :
    HolImmersionAt (fun u => (f u, p u)) x :=
  of_comp regAt_fst (h.holAt.prodMk hp) h
theorem prodMap (h : HolImmersionAt f x) {p : Z → W} (hp : HolImmersionAt p z) :
    HolImmersionAt (Prod.map f p) (x,z) := by
  obtain ⟨r,hr,er⟩ := h.exists_retract
  obtain ⟨s,hs,es⟩ := hp.exists_retract
  refine ⟨regAt_prodMap h.holAt hp.holAt, Prod.map r s, regAt_prodMap hr hs, ?_⟩
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually er,
    continuous_snd.continuousAt.tendsto.eventually es] with _ e e'
  exact Prod.ext e e'
end HolImmersionAt
namespace HolImmersion
theorem holAt (h : HolImmersion f) (x : X) : HolAt f x := (h x).holAt
theorem continuous (h : HolImmersion f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.holAt x).continuousAt
theorem isLocallyInjective (h : HolImmersion f) : IsLocallyInjective f :=
  isLocallyInjective_iff_nhds.mpr fun x => (h x).injOn
protected theorem id : HolImmersion (id : X → X) := fun _ => .id
theorem comp (hg : HolImmersion g) (hf : HolImmersion f) : HolImmersion (g ∘ f) :=
  fun _ => (hg _).comp (hf _)
theorem holEmbedding [CompactSpace X] [T2Space Y] (h : HolImmersion f)
    (hi : Injective f) : HolEmbedding f :=
  ⟨h, (h.continuous.isClosedEmbedding hi).isEmbedding⟩
end HolImmersion
namespace HolEmbedding
theorem holAt (h : HolEmbedding f) (x : X) : HolAt f x := h.holImmersion.holAt x
theorem continuous (h : HolEmbedding f) : Continuous f := h.isEmbedding.continuous
theorem injective (h : HolEmbedding f) : Injective f := h.isEmbedding.injective
protected theorem id : HolEmbedding (id : X → X) := ⟨.id, .id⟩
theorem comp (hg : HolEmbedding g) (hf : HolEmbedding f) : HolEmbedding (g ∘ f) :=
  ⟨hg.holImmersion.comp hf.holImmersion, hg.isEmbedding.comp hf.isEmbedding⟩
theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolEmbedding f) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f ∘ p) z ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k p z :=
  ⟨fun h' => ((h.holImmersion _).regAt_comp_iff
      (h.isEmbedding.continuousAt_iff.mpr h'.continuousAt)).mp h',
   fun h' => (h.holAt _).of_holAt.comp h'⟩
theorem of_comp (hg : ∀ y, HolAt g y) (hf : ∀ x, HolAt f x)
    (h : HolEmbedding (g ∘ f)) : HolEmbedding f := by
  have he : HolImmersion f := fun _ => .of_comp (hg _) (hf _) (h.holImmersion _)
  exact ⟨he, .of_comp he.continuous
    (continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt) h.isEmbedding⟩
theorem comp_iff (hg : HolEmbedding g) :
    HolEmbedding (g ∘ f) ↔ HolEmbedding f :=
  ⟨fun h => .of_comp hg.holAt (fun x => hg.regAt_comp_iff.mp (h.holAt x)) h, hg.comp⟩
theorem prodMk (h : HolEmbedding f) {p : X → Z} (hp : ∀ x, HolAt p x) :
    HolEmbedding (fun u => (f u, p u)) :=
  of_comp (fun _ => regAt_fst) (fun x => (h.holAt x).prodMk (hp x)) h
theorem prodMap (h : HolEmbedding f) {p : Z → W} (hp : HolEmbedding p) :
    HolEmbedding (Prod.map f p) :=
  ⟨fun _ => (h.holImmersion _).prodMap (hp.holImmersion _), h.isEmbedding.prodMap hp.isEmbedding⟩
end HolEmbedding
namespace HolIsoAt
theorem holImmersionAt (h : HolIsoAt f x) : HolImmersionAt f x :=
  ⟨h.holAt, let ⟨_,hr,e,_⟩ := h.exists_inverse; ⟨_,hr,e⟩⟩
theorem map_nhds_eq (h : HolIsoAt f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  have eg : Tendsto g (𝓝 (f x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg nhds e.self_of_nhds)
  refine le_antisymm h.holAt.continuousAt ?_
  simpa only [map_map, map_congr e', map_id] using map_mono (m := f) eg
theorem of_map_nhds (h : HolImmersionAt f x) (hm : 𝓝 (f x) ≤ map f (𝓝 x)) :
    HolIsoAt f x := by
  obtain ⟨g,hg,e⟩ := h.exists_retract
  refine ⟨h.holAt,g,hg,e,?_⟩
  apply Eventually.filter_mono hm
  exact eventually_map.mpr (e.fun_comp f)
protected theorem id : HolIsoAt id x := of_map_nhds .id (by simp)
theorem congr (h : HolIsoAt f x) (e : f =ᶠ[𝓝 x] f') : HolIsoAt f' x :=
  of_map_nhds (h.holImmersionAt.congr e)
    (by rw [← e.self_of_nhds, ← map_congr e, h.map_nhds_eq])
theorem comp (hg : HolIsoAt g (f x)) (hf : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x :=
  of_map_nhds (hg.holImmersionAt.comp hf.holImmersionAt)
    (by rw [← map_map, hf.map_nhds_eq, hg.map_nhds_eq]; exact le_rfl)
theorem exists_chart_subset {s : Set X} (h : HolIsoAt f x) (hs : s ∈ 𝓝 x) :
    ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f ∧ e.source ⊆ s := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp (inter_mem hs (e.and h.holAt.eventually))
  obtain ⟨V,hV,oV,hy⟩ := mem_nhds_iff.mp (e'.and hg.eventually)
  refine ⟨RegChart.ofPartialEquiv {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun _ h => ⟨h.2, show (g ∘ f) _ ∈ U by rw [(hU h.1).2.1]; exact h.1⟩
    map_target' := fun _ h => ⟨h.2, show (f ∘ g) _ ∈ V by rw [(hV h.1).1]; exact h.1⟩
    left_inv' := fun _ h => (hU h.1).2.1
    right_inv' := fun _ h => (hV h.1).1
  } ?_ ?_ (fun _ h => (hU h.1).2.2) (fun _ h => (hV h.1).2), ⟨hx,hy⟩,rfl,
    fun _ h => (hU h.1).1⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hU h).2.2.continuousAt.continuousWithinAt) oU oV
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hV h).2.continuousAt.continuousWithinAt) oV oU
theorem exists_chart (h : HolIsoAt f x) : ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f :=
  let ⟨e,a,b,_⟩ := h.exists_chart_subset univ_mem
  ⟨e,a,b⟩
end HolIsoAt
theorem RegChart.holIsoAt (e : Chart X Y) (hx : x ∈ e.source) : HolIsoAt e x :=
  ⟨e.regAt hx, e.symm, e.symm_regAt (e.map_source hx), e.eventually_left_inv hx,
    e.eventually_right_inv (e.map_source hx)⟩
namespace HolIsoAt
theorem hasDim_iff {n : ℕ} (h : HolIsoAt f x) : HasDim x n ↔ HasDim (f x) n := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.hasDim_iff hx).symm
theorem cdim_eq (h : HolIsoAt f x) : cdim x = cdim (f x) := by
  by_cases hx : ∃ n, HasDim x n
  · obtain ⟨n,hx⟩ := hx
    rw [hx.cdim_eq, (h.hasDim_iff.mp hx).cdim_eq]
  · have hy : ¬ ∃ n, HasDim (f x) n := by simpa only [h.hasDim_iff] using hx
    rw [cdim, cdim, dif_neg hx, dif_neg hy]
theorem eventually (h : HolIsoAt f x) : ∀ᶠ u in 𝓝 x, HolIsoAt f u := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.open_source.eventually_mem hx).mono fun _ => e.holIsoAt
theorem regAt_comp_iff {k : Reg} (h : HolIsoAt f x) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (g ∘ f) x ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k g (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact e.regAt_comp_iff (Reg.le_hol _) hx
theorem symm {r : Y → X} (h : HolIsoAt f x) (hr : r ∘ f =ᶠ[𝓝 x] id) :
    HolIsoAt r (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  refine (e.symm.holIsoAt (e.map_source hx)).congr ?_
  rw [← h.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [e.eventually_left_inv hx, hr] with _ a b using a.trans b.symm
theorem exists_symm (h : HolIsoAt f x) :
    ∃ r, HolIsoAt r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id ∧ f ∘ r =ᶠ[𝓝 (f x)] id :=
  let ⟨r,_,l,t⟩ := h.exists_inverse
  ⟨r,h.symm l,l,t⟩
theorem prodMap (h : HolIsoAt f x) {p : Z → W} (hp : HolIsoAt p z) :
    HolIsoAt (Prod.map f p) (x,z) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  obtain ⟨e',hz,rfl⟩ := hp.exists_chart
  exact (e.prod e').holIsoAt ⟨hx,hz⟩
theorem holImmersionAt_comp_iff (h : HolIsoAt f x) :
    HolImmersionAt (g ∘ f) x ↔ HolImmersionAt g (f x) := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  have lr : r (f x) = x := l.self_of_nhds
  refine ⟨fun hg => (HolImmersionAt.comp (g := g ∘ f) ?_ hr.holImmersionAt).congr (t.fun_comp g),
    fun hg => hg.comp h.holImmersionAt⟩
  rwa [lr]
theorem comp_iff (h : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt g (f x) :=
  ⟨fun hg => of_map_nhds (h.holImmersionAt_comp_iff.mp hg.holImmersionAt)
    (by rw [← h.map_nhds_eq, map_map, hg.map_nhds_eq]; exact le_rfl),
   fun hg => hg.comp h⟩
theorem postcomp_iff (h : HolIsoAt g (f x)) (hf : ContinuousAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt f x := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  exact ⟨fun hg => (hr.comp (f := g ∘ f) hg).congr (l.comp_tendsto hf), h.comp⟩
theorem isLocalHomeomorph (h : ∀ x, HolIsoAt f x) : IsLocalHomeomorph f := by
  intro x
  obtain ⟨e,hx,rfl⟩ := (h x).exists_chart
  exact ⟨e.toOpenPartialHomeomorph,hx,rfl⟩
theorem subtype_val {s : Set X} {p : s} (h : s ∈ 𝓝 (p : X)) :
    HolIsoAt Subtype.val p :=
  (Chart.subtype s ⟨_,p.2⟩).holIsoAt (mem_interior_iff_mem_nhds.mpr h)
theorem ofHomeomorph (e : X ≃ₜ Y) (he : HolAt e x) (hs : HolAt e.symm (e x)) :
    HolIsoAt e x :=
  ⟨he, e.symm, hs, .of_forall (e.symm_apply_apply), .of_forall (e.apply_symm_apply)⟩
end HolIsoAt
theorem HolEmbedding.subtype_val {s : Set X} (hs : IsOpen s) :
    HolEmbedding (Subtype.val : s → X) :=
  ⟨fun p => (HolIsoAt.subtype_val (hs.mem_nhds p.2)).holImmersionAt, .subtypeVal⟩
theorem HolEmbedding.ofHomeomorph (e : X ≃ₜ Y) (he : ∀ x, HolAt e x)
    (hs : ∀ y, HolAt e.symm y) : HolEmbedding e :=
  ⟨fun _ => (HolIsoAt.ofHomeomorph e (he _) (hs _)).holImmersionAt, e.isEmbedding⟩
theorem HolEmbedding.holIsoAt_range (h : HolEmbedding f) (x : X) :
    HolIsoAt h.isEmbedding.toHomeomorph x :=
  .of_map_nhds
    (.of_comp regAt_subtype_val (regAt_subtype.mpr (h.holAt x)) (h.holImmersion x))
    (Homeomorph.map_nhds_eq _ x).ge
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Basic ===
section
section
noncomputable section
open CategoryTheory Topology
namespace AlgebraicGeometry
variable {X Y Z S S' : Scheme.{0}}
namespace Scheme.pt
public abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance
public instance complexTopology : TopologicalSpace (X.pt ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)
private theorem isOpen_aux_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (g.pt ⁻¹' t) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
theorem complexTopology_affine (R : Type) [CommRing R] :
    (complexTopology (X := Sp R)) = affineComplexTopology R := by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid : (Scheme.Hom.pt (𝟙 (Sp R)) : (Sp R).pt ℂ → _) = id := funext pt_id
    simpa only [hid, Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let := affineComplexTopology A
    let := affineComplexTopology R
    suffices Continuous[affineComplexTopology A, affineComplexTopology R] g.pt from
      ht.preimage this
    rw [affineComplexTopology, affineComplexTopology, continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def, Sp.map_pt, Sp.toRingHom_pt, continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom
theorem isOpen_complex_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X), IsOpen (g.pt ⁻¹' t) := by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]
end Scheme.pt
theorem Scheme.Hom.continuous_pt (f : X ⟶ Y) : Continuous (f.pt : X.pt ℂ → _) := by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h : f.pt ∘ g.pt = ((g ≫ f).pt : (Sp R).pt ℂ → _) :=
    funext fun x => (pt.pt_comp g f x).symm
  rw [← Set.preimage_comp, h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R (g ≫ f)
namespace Sp
variable (R : Type) [CommRing R]
theorem isEmbedding_toRingHom : IsEmbedding
    (fun x : (Sp R).pt ℂ => (x.toRingHom : R → ℂ)) := by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩, fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)
theorem continuous_toRingHom_apply (r : R) :
    Continuous (fun x : (Sp R).pt ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous
variable {R}
theorem continuous_toRingHom {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ}
    (h : Continuous x) (r : R) : Continuous (fun t => (x t).toRingHom r) :=
  (continuous_toRingHom_apply R r).comp h
theorem continuous_point_iff {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ} :
    Continuous x ↔ ∀ r : R, Continuous (fun t => (x t).toRingHom r) :=
  (isEmbedding_toRingHom R).continuous_iff.trans continuous_pi_iff
theorem continuous_pt_iff {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ} :
    Continuous (fun t => pt (x t)) ↔ ∀ r : R, Continuous (fun t => x t r) := by
  rw [continuous_point_iff]
  simp only [toRingHom_pt]
theorem continuous_pt {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ}
    (h : ∀ r : R, Continuous (fun t => x t r)) : Continuous (fun t => pt (x t)) :=
  continuous_pt_iff.mpr h
end Sp
namespace Scheme.Hom
public abbrev An (π : X ⟶ S) (s : S.pt ℂ) : Type := {x : X.pt ℂ // π.pt x = s}
variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}
public def anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') : π.An s → π'.An s' :=
  fun x => ⟨f.pt x.1, h x⟩
section Square
variable {π' : Y ⟶ S'} {s' : S'.pt ℂ}
  (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s')
@[simp]
theorem anOf_val (x : π.An s) : (f.anOf h x).1 = f.pt x.1 := rfl
theorem continuous_anOf : Continuous (f.anOf h) :=
  (f.continuous_pt.comp continuous_subtype_val).subtype_mk _
variable (k : S ⟶ S') (w : f ≫ π' = π ≫ k) (hs : k.pt s = s')
public def anSq (w : f ≫ π' = π ≫ k) (hs : k.pt s = s') : π.An s → π'.An s' :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, pt.pt_comp, x.2, hs])
@[simp]
theorem anSq_val (x : π.An s) : (f.anSq k w hs x).1 = f.pt x.1 := rfl
theorem continuous_anSq : Continuous (f.anSq k w hs) :=
  f.continuous_anOf _
end Square
section Triangle
variable {π' : Y ⟶ S} (w : f ≫ π' = π)
public def an (w : f ≫ π' = π) : π.An s → π'.An s :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, x.2])
@[simp]
theorem an_val (x : π.An s) : (f.an w x).1 = f.pt x.1 := rfl
theorem continuous_an : Continuous (f.an (s := s) w) :=
  f.continuous_anOf _
theorem an_id (h : 𝟙 X ≫ π = π) :
    an (𝟙 X) (s := s) h = id :=
  funext fun _ => Subtype.ext (pt.pt_id _)
theorem an_comp {π'' : Z ⟶ S} (g : Y ⟶ Z) (w' : g ≫ π'' = π') :
    (f ≫ g).an (π := π) (π' := π'') (s := s)
        (by rw [Category.assoc, w', w]) = (g.an w') ∘ (f.an w) :=
  funext fun _ => Subtype.ext (pt.pt_comp _ _ _)
end Triangle
end Scheme.Hom
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Plots ===
section
section
noncomputable section
open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.Analytic
namespace AlgebraicGeometry
variable {X Y S S' : Scheme.{0}} {k : Reg}
namespace Scheme.pt
public instance complexPlots : Plots (X.pt ℂ) where
  PlotAt k _ p t :=
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (q : _ → (Sp R).pt ℂ),
      p =ᶠ[𝓝 t] g.pt ∘ q ∧
      OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => ((q z).toRingHom : R → ℂ)) t
  congr := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ e
    exact ⟨R, i, g, q, e.symm.trans h, hq⟩
  eventually := by
    rintro _ _ _ _ ⟨R, i, g, q, h, hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h, hq.eventually] with _ e a
    exact ⟨R, i, g, q, e, a⟩
  continuousAt := by
    rintro _ _ _ t ⟨R, i, g, q, h, hq⟩
    have hc : ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact (g.continuous_pt.continuousAt.comp hc).congr h.symm
  const := by
    intro _ _ _ c
    refine ⟨ℂ, inferInstance, c.hom, fun _ => ⟨𝟙 _⟩, .of_forall fun _ => ?_, regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ he
    exact ⟨R, i, g, q, h, hq.mono he⟩
  precomp := by
    rintro _ _ _ _ v _ ⟨R, i, g, q, h, hq⟩ hv
    exact ⟨R, i, g, q ∘ v, hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩
end Scheme.pt
namespace Scheme.Hom
theorem regAt_pt (f : X ⟶ Y) (x : X.pt ℂ) : OAI.NumberTheory.Transcendence.Analytic.RegAt k f.pt x := by
  refine Eventually.of_forall fun _ => ⟨f.continuous_pt.continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨R, i, g, q, h, hq⟩
  refine ⟨R, i, g ≫ f, q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, pt.pt_comp]
variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}
theorem regAt_anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)
theorem regAt_anSq {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (g : S ⟶ S') (w : f ≫ π' = π ≫ g) (hs : g.pt s = s') (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anSq g w hs) x := f.regAt_anOf _ x
theorem regAt_an {π' : Y ⟶ S} (w : f ≫ π' = π) (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.an w) x := f.regAt_anOf _ x
end Scheme.Hom
namespace Sp
variable {R : Type} [CommRing R]
theorem regAt_toRingHom_apply (x : (Sp R).pt ℂ) (r : R) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.toRingHom r) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨A, i, g, q, h, hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g, Sp.map_pt, Sp.toRingHom_pt]
  rfl
theorem regAt_toRingHom (x : (Sp R).pt ℂ) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => (y.toRingHom : R → ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)
variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
theorem regAt_point_iff {x : T → (Sp R).pt ℂ} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k x t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => ((x t).toRingHom : R → ℂ)) t := by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx, fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt, ?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R, inferInstance, 𝟙 _, x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩
theorem regAt_pt_iff {x : T → R →+* ℂ} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => Sp.pt (x t)) t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]
theorem regOn_point_iff {s : Set T} (hs : IsOpen s) {x : T → (Sp R).pt ℂ} :
    RegOn k x s ↔ ∀ r : R, RegOn k (fun t => (x t).toRingHom r) s := by
  simp only [RegOn, regAt_point_iff, regAt_pi']
  exact ⟨fun h r _ ht => (h ht).self_of_nhds r,
    fun h _ ht => (hs.eventually_mem ht).mono fun _ hu r => h r hu⟩
theorem regOn_pt_iff {s : Set T} (hs : IsOpen s) {x : T → R →+* ℂ} :
    RegOn k (fun t => Sp.pt (x t)) s ↔ ∀ r : R, RegOn k (fun t => x t r) s := by
  rw [regOn_point_iff hs]
  simp only [Sp.toRingHom_pt]
end Sp
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Eval ===
section
section
noncomputable section
open CategoryTheory Topology Filter OAI.NumberTheory.Transcendence.Analytic
namespace AlgebraicGeometry
variable {X Y S : Scheme.{0}} {R : Type} [CommRing R] {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
namespace Sp
theorem complex_support_mem (x : (Sp R).pt ℂ) (r : R) :
    x.support ∈ PrimeSpectrum.basicOpen r ↔ x.toRingHom r ≠ 0 := by
  rw [← pt_toRingHom x, toRingHom_pt]
  change (¬¬IsUnit (x.toRingHom r)) ↔ _
  simp
theorem continuous_support :
    Continuous (fun x : (Sp R).pt ℂ => x.support) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r,rfl⟩
  have e : ((fun x : (Sp R).pt ℂ => x.support) ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum _)))
      = {x | x.toRingHom r ≠ 0} := Set.ext fun x => complex_support_mem x r
  erw [e]
  exact isOpen_ne_fun (continuous_toRingHom_apply R r) continuous_const
end Sp
theorem Scheme.pt.continuous_support :
    Continuous (fun x : X.pt ℂ => x.support) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact hU.preimage (g.continuous.comp Sp.continuous_support)
namespace Sp
private lemma exists_fraction (x : Sp R) (a : (Sp R).Os x) :
    ∃ r s : R, IsUnit (raw s x) ∧ a * raw s x = raw r x := by
  let p : PrimeSpectrum R := x
  let B := (Spec.structureSheaf R).presheaf.stalk p
  have h (r) : raw r x = algebraMap R B r := raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B s
  · rw [h,h]
    exact e
theorem regAt_eval {x : (Sp R).pt ℂ} {f : (Sp R).Raw}
    (h : (Sp R).RegAt x.support f) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.eval f) x := by
  obtain ⟨r,s,u,e⟩ := exists_fraction _ (f x.support)
  have hs : x.toRingHom s ≠ 0 := by
    rw [← eval_raw]
    exact (u.map x.evalOs).ne_zero
  have he := (h.mul (regAt_raw s _)).eventuallyEq (regAt_raw r _) e
  apply ((regAt_toRingHom_apply x r).div (regAt_toRingHom_apply x s) hs).congr
  filter_upwards [continuous_support.continuousAt.tendsto.eventually he,
      (continuous_toRingHom_apply R s).continuousAt.eventually_ne hs] with y ey hy
  apply (div_eq_iff hy).mpr
  rw [← eval_raw, ← eval_raw, ← map_mul]
  exact y.eval_congr ey.symm
end Sp
section Final
variable {Z : Type*} [TopologicalSpace Z] {f : X.pt ℂ → Z} {U : Set (X.pt ℂ)}
theorem Scheme.pt.continuousOn_iff (hU : IsOpen U) :
    ContinuousOn f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      ContinuousOn (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h R _ g => h.comp g.continuous_pt.continuousOn (fun _ => id), fun h => ?_⟩
  rw [continuousOn_open_iff hU]
  intro V hV
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact (h R g).isOpen_inter_preimage (hU.preimage g.continuous_pt) hV
variable [Plots Z]
theorem regOn_pt_iff (hU : IsOpen U) :
    RegOn k f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      RegOn k (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h _ _ g _ hx => (h hx).comp (g.regAt_pt _), fun h => ?_⟩
  have hc := (Scheme.pt.continuousOn_iff hU).mpr
    (fun R _ g => (h R g).continuousOn)
  intro x hx
  filter_upwards [hU.eventually_mem hx] with y hy
  refine ⟨hc.continuousAt (hU.mem_nhds hy), ?_⟩
  rintro l le _ p s rfl ⟨R, _, g, q, e, hq⟩
  rw [e.eq_of_nhds] at hy
  exact (((h R g hy).mono le).comp (Sp.regAt_point_iff.mpr hq)).plotAt.congr (e.symm.fun_comp f)
end Final
theorem Scheme.pt.regAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun y => y.eval f) x := by
  obtain ⟨U,hx,hU⟩ := h.exists_regOn
  have ho := U.isOpen.preimage continuous_support
  refine (regOn_pt_iff ho).mpr ?_ hx
  intro R _ g
  simp only [Function.comp_def, eval_pt]
  intro y hy
  exact Sp.regAt_eval ((hU _ hy).map g _)
theorem Scheme.RegAt.holAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    HolAt (fun y => y.eval f) x := pt.regAt_eval h
theorem Scheme.pt.continuousAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ContinuousAt (fun y => y.eval f) x :=
  h.holAt_eval.continuousAt
namespace Scheme.pt
variable {I : Type*} {l : Filter I}
theorem exists_affine (x : X.pt ℂ) :
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (_ : IsOpenImmersion g)
      (y : (Sp R).pt ℂ), g.pt y = x := by
  let f := X.affineCover.f (X.affineCover.idx x.support)
  have h : x.support ∈ Set.range f := X.affineCover.covers _
  have : IsOpenImmersion f := by unfold f; infer_instance
  have e := x.pt_lift f h
  exact ⟨_, _, f, this, _, e⟩
theorem eventually_range_pt (g : X ⟶ Y) [IsOpenImmersion g] (x : X.pt ℂ)
    {v : I → Y.pt ℂ}
    (h : Tendsto (fun i => (v i).support) l (𝓝 (g.pt x).support)) :
    ∀ᶠ i in l, v i ∈ Set.range g.pt := by
  have := g.isOpenEmbedding.isOpen_range.eventually_mem
    (show (g.pt x).support ∈ Set.range g from ⟨_,rfl⟩)
  exact (h.eventually this).mono fun _ => (mem_range_pt_iff _ _).mpr
theorem pull_eval (g : X ⟶ Y) [SurjectiveOnStalks g]
    {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ∃ s : Y.Raw, Y.RegAt (g.pt x).support s ∧
      ∀ᶠ z in 𝓝 x.support, g.rawMap s z = f z := by
  obtain ⟨a,e⟩ := g.stalkMap_surjective x.support (f x.support)
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  exact ⟨s,hs,(hs.map g _).eventuallyEq h e⟩
section Limit
public def EvalLimit (u : I → X.pt ℂ) (l : Filter I) (x : X.pt ℂ) : Prop :=
  Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
  ∀ f : X.Raw, X.RegAt x.support f →
    Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f))
variable {u : I → X.pt ℂ} {x : X.pt ℂ}
theorem EvalLimit.of_preimmersion
    (g : X ⟶ Y) [IsPreimmersion g] {v : I → Y.pt ℂ}
    (h : EvalLimit v l (g.pt x)) (e : v =ᶠ[l] g.pt ∘ u) :
    EvalLimit u l x := by
  have hc : Tendsto (fun i => (u i).support) l (𝓝 x.support) :=
    g.isEmbedding.tendsto_nhds_iff.mpr (h.1.congr' (e.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  have ht := h.2 s hs
  rw [eval_pt, x.eval_congr es.self_of_nhds] at ht
  apply ht.congr'
  filter_upwards [e,hc.eventually es] with i ei hi
  rw [ei, Function.comp_apply, eval_pt]
  exact (u i).eval_congr hi
theorem EvalLimit.tendsto_affine {u : I → (Sp R).pt ℂ} {x : (Sp R).pt ℂ}
    (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  rw [(Sp.isEmbedding_toRingHom R).tendsto_nhds_iff,tendsto_pi_nhds]
  intro r
  simpa only [Sp.eval_raw] using! h.2 _ (Sp.regAt_raw r _)
theorem EvalLimit.tendsto (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  classical
  obtain ⟨R,_,g,_,z,rfl⟩ := exists_affine x
  let v : I → (Sp R).pt ℂ := fun i =>
    if h : u i ∈ Set.range g.pt then h.choose else z
  have e : g.pt ∘ v =ᶠ[l] u := by
    filter_upwards [eventually_range_pt g z h.1] with i hi
    simp only [Function.comp_apply,v,dif_pos hi]
    exact hi.choose_spec
  have hv := (EvalLimit.of_preimmersion g h e.symm).tendsto_affine
  exact (g.continuous_pt.continuousAt.tendsto.comp hv).congr' e
theorem tendsto_iff : Tendsto u l (𝓝 x) ↔
    Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
    ∀ f : X.Raw, X.RegAt x.support f →
      Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f)) :=
  ⟨fun h => ⟨continuous_support.continuousAt.tendsto.comp h,
    fun _ hf => (continuousAt_eval hf).tendsto.comp h⟩,
   EvalLimit.tendsto⟩
end Limit
omit [Plots T] in
theorem continuousAt_iff {u : T → X.pt ℂ} : ContinuousAt u t ↔
    ContinuousAt (fun z => (u z).support) t ∧
    ∀ f : X.Raw, X.RegAt (u t).support f → ContinuousAt (fun z => (u z).eval f) t :=
  tendsto_iff
section Regular
public def EvalReg (k : Reg) (u : T → X.pt ℂ) (t : T) : Prop :=
  ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
    ∀ f : X.Raw, X.RegAt (u z).support f → (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun w => (u w).eval f) z
variable {u : T → X.pt ℂ}
theorem EvalReg.of_preimmersion (g : X ⟶ Y) [IsPreimmersion g]
    {v : T → Y.pt ℂ} (h : EvalReg k v t) (e : v =ᶠ[𝓝 t] g.pt ∘ u) :
    EvalReg k u t := by
  unfold EvalReg
  filter_upwards [h,e.eventuallyEq_nhds] with z hz ez
  have hc : ContinuousAt (fun w => (u w).support) z :=
    g.isEmbedding.continuousAt_iff.mpr (hz.1.congr (ez.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  apply (hz.2 s (by rw [ez.eq_of_nhds]; exact hs)).congr
  filter_upwards [ez,hc.tendsto.eventually es] with w ew hw
  rw [ew, Function.comp_apply, eval_pt]
  exact (u w).eval_congr hw
theorem EvalReg.affine {u : T → (Sp R).pt ℂ} (h : EvalReg k u t) : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [Sp.regAt_point_iff, regAt_pi']
  filter_upwards [h] with z hz
  intro r
  simpa only [Sp.eval_raw] using! hz.2 _ (Sp.regAt_raw r _)
theorem EvalReg.regAt (h : EvalReg k u t) : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  classical
  obtain ⟨R,_,g,_,x,hx⟩ := exists_affine (u t)
  let v : T → (Sp R).pt ℂ := fun z =>
    if h : u z ∈ Set.range g.pt then h.choose else x
  have he : ∀ᶠ z in 𝓝 t, u z ∈ Set.range g.pt :=
    eventually_range_pt g x (by rw [hx]; exact h.self_of_nhds.1)
  have e : g.pt ∘ v =ᶠ[𝓝 t] u := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,v,dif_pos hz]
    exact hz.choose_spec
  have hv := (EvalReg.of_preimmersion g h e.symm).affine
  exact ((g.regAt_pt _).comp hv).congr e
theorem regAt_iff : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
      ∀ f : X.Raw, X.RegAt (u z).support f → (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun w => (u w).eval f) z :=
  ⟨fun h => h.eventually.mono (fun _ hz =>
      ⟨continuous_support.continuousAt.comp hz.continuousAt,
       fun _ hf => (regAt_eval hf).comp hz⟩),
    EvalReg.regAt⟩
end Regular
end Scheme.pt
namespace Scheme.Hom
variable (f : X ⟶ Y)
theorem range_pt_support [SurjectiveOnStalks f] {K : Type} [Field K] :
    Set.range (f.pt : X.pt K → _) = pt.support ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,hz⟩
    let g := y.evalOs' _ hz.symm
    have hk : RingHom.ker (f.mapOs z) ≤ RingHom.ker g := by
      intro a ha
      apply RingHom.mem_ker.mpr
      by_contra h
      have hu := (isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
      exact (hu.map (f.mapOs z)).ne_zero ha
    let h := (f.mapOs z).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
    have e : h.comp (f.mapOs z) = g := RingHom.liftOfSurjective_comp ..
    refine ⟨(X.ptOs z).map h, ?_⟩
    rw [pt.pt_map, pt_ptOs, pt.map_map,e]
    exact y.ptOs_map_evalOs' _ _
theorem isEmbedding_pt [IsPreimmersion f] :
    IsEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x =>
    le_antisymm (map_le_iff_le_comap.mp f.continuous_pt.continuousAt) ?_), f.pt_injective⟩
  have ht : Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
    map_le_iff_le_comap.mpr le_rfl
  exact tendsto_id'.mp (pt.EvalLimit.of_preimmersion f (u := id)
    (pt.tendsto_iff.mp ht) .rfl).tendsto
theorem isOpenEmbedding_pt [IsOpenImmersion f] :
    IsOpenEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isOpenEmbedding.isOpen_range.preimage pt.continuous_support
theorem isClosedEmbedding_pt [IsClosedImmersion f] :
    IsClosedEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isClosedEmbedding.isClosed_range.preimage pt.continuous_support
theorem regAt_pt_comp_iff [IsPreimmersion f] {u : T → X.pt ℂ} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => f.pt (u z)) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t :=
  ⟨fun h => (pt.EvalReg.of_preimmersion f (pt.regAt_iff.mp h) .rfl).regAt,
    fun h => (f.regAt_pt _).comp h⟩
variable {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
public def anSupport (π : X ⟶ S) (s : S.pt ℂ) : C(π.An s, X) :=
  ⟨fun x => x.1.support, pt.continuous_support.comp continuous_subtype_val⟩
theorem regAt_eval {x : π.An s} {v : X.Raw} (h : X.RegAt x.1.support v) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun y : π.An s => y.1.eval v) x :=
  (pt.regAt_eval h).comp regAt_subtype_val
theorem regAt_an_iff {u : T → π.An s} : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).1.support) z ∧
      ∀ v : X.Raw, X.RegAt (u z).1.support v → (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun w => (u w).1.eval v) z :=
  regAt_subtype.trans pt.regAt_iff
theorem tendsto_an_iff {I : Type*} {l : Filter I} {u : I → π.An s} {x : π.An s} :
    Tendsto u l (𝓝 x) ↔
      Tendsto (fun i => (u i).1.support) l (𝓝 x.1.support) ∧
      ∀ v : X.Raw, X.RegAt x.1.support v →
        Tendsto (fun i => (u i).1.eval v) l (𝓝 (x.1.eval v)) :=
  IsEmbedding.subtypeVal.tendsto_nhds_iff.trans pt.tendsto_iff
theorem support_an (w : f ≫ π' = π) (x : π.An s) :
    (f.an w x).1.support = f x.1.support := rfl
theorem isEmbedding_an [IsPreimmersion f] (w : f ≫ π' = π) :
    IsEmbedding (f.an (s := s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)
theorem regAt_an_comp_iff [IsPreimmersion f] (w : f ≫ π' = π) {u : T → π.An s} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => f.an w (u z)) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [regAt_subtype, regAt_subtype]
  exact f.regAt_pt_comp_iff
theorem range_an_support [SurjectiveOnStalks f] (w : f ≫ π' = π) :
    Set.range (f.an (s := s) w) = (π'.anSupport s) ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩ : y.1 ∈ Set.range f.pt := by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x, by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩
theorem isOpenEmbedding_an [IsOpenImmersion f] (w : f ≫ π' = π) :
    IsOpenEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩
theorem isClosedEmbedding_an [IsClosedImmersion f] (w : f ≫ π' = π) :
    IsClosedEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isClosedEmbedding.isClosed_range.preimage (π'.anSupport s).continuous⟩
public def chartOpenAux {U V : Type} [TopologicalSpace U] [Plots U]
    [TopologicalSpace V] [Plots V] [Nonempty U]
    (g : U → V) (h : IsOpenEmbedding g) (hg : ∀ u, HolAt g u)
    (hi : ∀ (v : V → U) (x : V), HolAt (fun z => g (v z)) x → HolAt v x) :
    Chart U V where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph g
  regOn _ _ := hg _
  regOn_symm := by
    let e := h.toOpenPartialHomeomorph g
    intro x hx
    exact hi _ x (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))
public def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
    Chart (X.pt ℂ) (Y.pt ℂ) :=
  chartOpenAux f.pt f.isOpenEmbedding_pt f.regAt_pt (fun _ _ => f.regAt_pt_comp_iff.mp)
public def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w : f ≫ π' = π) :
    Chart (π.An s) (π'.An s) :=
  chartOpenAux (f.an w) (f.isOpenEmbedding_an w) (f.regAt_an w)
    (fun _ _ => (f.regAt_an_comp_iff w).mp)
variable [IsOpenImmersion f]
section
variable [Nonempty (X.pt ℂ)]
@[simp] theorem ptOpenChart_source : f.ptOpenChart.source = Set.univ := rfl
@[simp] theorem ptOpenChart_target : f.ptOpenChart.target = Set.range f.pt :=
  f.isOpenEmbedding_pt.toOpenPartialHomeomorph_target _
@[simp] theorem coe_ptOpenChart : (f.ptOpenChart : X.pt ℂ → Y.pt ℂ) = f.pt := rfl
end
section
variable [Nonempty (π.An s)] (w : f ≫ π' = π)
@[simp] theorem anOpenChart_source :
    (f.anOpenChart (s := s) w).source = Set.univ := rfl
@[simp] theorem anOpenChart_target :
    (f.anOpenChart (s := s) w).target = Set.range (f.an w) :=
  (f.isOpenEmbedding_an w).toOpenPartialHomeomorph_target _
@[simp] theorem coe_anOpenChart :
    (f.anOpenChart w : π.An s → π'.An s) = f.an w := rfl
end
end Scheme.Hom
namespace Scheme.pt
open CategoryTheory.Limits
public def prodPair (x : X.pt ℂ) (y : Y.pt ℂ) : (X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩
lemma fst_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x := pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y := pt.ext (prod.lift_snd ..)
lemma prodPair_eq (z : (X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))
private lemma holPair_affine {A : Type} [CommRing A]
    (f : Sp R ⟶ X) (g : Sp A ⟶ Y)
    (w : (Sp R).pt ℂ × (Sp A).pt ℂ) :
    HolAt (fun z => prodPair (f.pt z.1) (g.pt z.2)) w := by
  let V := (Sp R).pt ℂ × (Sp A).pt ℂ
  let H : Subalgebra ℂ (V → ℂ) :=
    { carrier := {p | ∀ z, HolAt p z}
      algebraMap_mem' := fun _ _ => regAt_const
      add_mem' := fun a b z => (a z).add (b z)
      mul_mem' := fun a b z => (a z).mul (b z) }
  let a := (RingHom.pi fun z : V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b := (RingHom.pi fun z : V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p := prod.lift (Sp.map a ≫ f) (Sp.map b ≫ g)
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
    pt_comp, pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt]
  have ha : (φ z).comp a = z.1.toRingHom := RingHom.ext fun _ => rfl
  have hb : (φ z).comp b = z.2.toRingHom := RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]
lemma holPair (w : X.pt ℂ × Y.pt ℂ) : HolAt (fun z => prodPair z.1 z.2) w := by
  obtain ⟨x,y⟩ := w
  obtain ⟨R,_,f,_,x,rfl⟩ := exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩ := exists_affine y
  have : Nonempty ((Sp R).pt ℂ) := ⟨x⟩
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x := (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)
public def prodHomeomorph (X Y : Scheme.{0}) : (X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z := (Hom.pt prod.fst z, Hom.pt prod.snd z)
  invFun w := ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv := prodPair_eq
  right_inv _ := Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun := (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt
theorem regAt_prodHomeomorph (z : (X ⨯ Y).pt ℂ) : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (prodHomeomorph X Y) z :=
  (Hom.regAt_pt _ _).prodMk (Hom.regAt_pt _ _)
theorem regAt_prodHomeomorph_symm (w : X.pt ℂ × Y.pt ℂ) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (prodHomeomorph X Y).symm w :=
  (holPair w).mono (Reg.le_hol _)
theorem regAt_prod_iff {u : T → (X ⨯ Y).pt ℂ} : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => Hom.pt prod.fst (u z)) t ∧ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => Hom.pt prod.snd (u z)) t :=
  ⟨fun h => ⟨(Hom.regAt_pt _ _).comp h, (Hom.regAt_pt _ _).comp h⟩,
   fun h => ((regAt_prodHomeomorph_symm _).comp (h.1.prodMk h.2)).congr
    (Eventually.of_forall fun _ => prodPair_eq _)⟩
end Scheme.pt
open CategoryTheory.Limits
section Pullback
variable {P : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)
include h
theorem isImmersion_prod_of_isPullback : IsImmersion (prod.lift a b) := by
  have hd : IsPullback (a ≫ f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e)
    · intro _ u v e
      have e₁ : (v ≫ prod.fst) ≫ f = u := by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e.symm
      have e₂ : (v ≫ prod.snd) ≫ g = u := by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · rw [← Category.assoc, h.lift_fst, e₁]
      · apply prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd]
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance
open Scheme
theorem _root_.CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
  have := isImmersion_prod_of_isPullback h
  have e : (pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z, b.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt
theorem _root_.CategoryTheory.IsPullback.regAt_pt_iff {u : T → P.pt ℂ} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => a.pt (u z)) t ∧ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => b.pt (u z)) t := by
  have := isImmersion_prod_of_isPullback h
  rw [← (prod.lift a b).regAt_pt_comp_iff, pt.regAt_prod_iff]
  simp only [← pt.pt_comp, prod.lift_fst, prod.lift_snd]
theorem _root_.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩
variable {y : Y.pt ℂ} {s : S.pt ℂ} (e : g.pt y = s)
theorem _root_.CategoryTheory.IsPullback.regAt_anSq_iff {u : T → b.An y} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (a.anSq g h.w e ∘ u) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [regAt_subtype, regAt_subtype, h.regAt_pt_iff]
  refine (and_iff_left ?_).symm
  exact regAt_const.congr (.of_forall fun z => (u z).2.symm)
theorem _root_.CategoryTheory.IsPullback.bijective_anSq :
    Function.Bijective (a.anSq g h.w e) := by
  constructor
  · intro x x' hx
    exact Subtype.ext (h.isEmbedding_pt.injective
      (Prod.ext (congrArg Subtype.val hx) (x.2.trans x'.2.symm)))
  · intro x
    have : (x.1,y) ∈ Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
      rw [h.range_pt]
      exact x.2.trans e.symm
    obtain ⟨z,hz⟩ := this
    exact ⟨⟨z,congrArg Prod.snd hz⟩,Subtype.ext (congrArg Prod.fst hz)⟩
public def _root_.CategoryTheory.IsPullback.anHomeomorph : b.An y ≃ₜ f.An s where
  toEquiv := Equiv.ofBijective _ (h.bijective_anSq e)
  continuous_toFun := a.continuous_anSq g h.w e
  continuous_invFun := by
    let v := Equiv.ofBijective _ (h.bijective_anSq e)
    refine continuous_iff_continuousAt.mpr fun x => OAI.NumberTheory.Transcendence.Analytic.RegAt.continuousAt
      (k := .hol) ((h.regAt_anSq_iff e).mp ?_)
    exact regAt_id.congr (.of_forall fun z => (v.apply_symm_apply z).symm)
theorem _root_.CategoryTheory.IsPullback.coe_anHomeomorph :
    ⇑(h.anHomeomorph e) = a.anSq g h.w e := rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anHomeomorph (x : b.An y) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (h.anHomeomorph e) x := a.regAt_anSq g h.w e x
theorem _root_.CategoryTheory.IsPullback.regAt_anHomeomorph_symm (x : f.An s) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (h.anHomeomorph e).symm x :=
  (h.regAt_anSq_iff e).mp (regAt_id.congr (.of_forall fun z =>
    ((h.anHomeomorph e).apply_symm_apply z).symm))
section
variable {π : P ⟶ S} (w : a ≫ f = π)
theorem _root_.CategoryTheory.IsPullback.regAt_anPair_iff {u : T → π.An s} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (a.an w ∘ u) t ∧ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (b.an (h.w.symm.trans w) ∘ u) t := by
  rw [regAt_subtype, h.regAt_pt_iff,
    regAt_subtype, regAt_subtype]
  rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anProd_iff {u : T → π.An s} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => (a.an w (u z), b.an (h.w.symm.trans w) (u z))) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [h.regAt_anPair_iff w]
  exact ⟨fun hu => ⟨hu.fst, hu.snd⟩, fun hu => hu.1.prodMk hu.2⟩
theorem _root_.CategoryTheory.IsPullback.bijective_anProd :
    Function.Bijective (fun z : π.An s => (a.an w z, b.an (h.w.symm.trans w) z)) := by
  constructor
  · intro x x' hx
    exact Subtype.ext (h.isEmbedding_pt.injective
      (congrArg (fun p => (p.1.1, p.2.1)) hx))
  · rintro ⟨x,y⟩
    have : (x.1,y.1) ∈ Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
      rw [h.range_pt]
      exact x.2.trans y.2.symm
    obtain ⟨z,hz⟩ := this
    have hx : a.pt z = x.1 := congrArg Prod.fst hz
    exact ⟨⟨z,by rw [← w,pt.pt_comp,hx,x.2]⟩,
      Prod.ext (Subtype.ext hx) (Subtype.ext (congrArg Prod.snd hz))⟩
public def _root_.CategoryTheory.IsPullback.anProdHomeomorph :
    π.An s ≃ₜ f.An s × g.An s where
  toEquiv := Equiv.ofBijective _ (h.bijective_anProd w)
  continuous_toFun := (a.continuous_an w).prodMk (b.continuous_an (h.w.symm.trans w))
  continuous_invFun := by
    let v := Equiv.ofBijective _ (h.bijective_anProd (s := s) w)
    refine continuous_iff_continuousAt.mpr fun x => OAI.NumberTheory.Transcendence.Analytic.RegAt.continuousAt
      (k := .hol) ((h.regAt_anProd_iff w).mp ?_)
    exact regAt_id.congr (.of_forall fun z => (v.apply_symm_apply z).symm)
theorem _root_.CategoryTheory.IsPullback.anProdHomeomorph_apply (x : π.An s) :
    h.anProdHomeomorph w x = (a.an w x, b.an (h.w.symm.trans w) x) := rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anProdHomeomorph (x : π.An s) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (h.anProdHomeomorph w) x :=
  (a.regAt_an w x).prodMk (b.regAt_an (h.w.symm.trans w) x)
theorem _root_.CategoryTheory.IsPullback.regAt_anProdHomeomorph_symm (x : f.An s × g.An s) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (h.anProdHomeomorph w).symm x :=
  (h.regAt_anProd_iff w).mp (regAt_id.congr (.of_forall fun z =>
    ((h.anProdHomeomorph w).apply_symm_apply z).symm))
end
end Pullback
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Separated ===
section
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry
variable {P X Y S : Scheme.{0}}
section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)
public def _root_.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)
theorem _root_.CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl
variable {k : Reg}
theorem _root_.CategoryTheory.IsPullback.regAt_ptHomeomorph (z : P.pt ℂ) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k h.ptHomeomorph z :=
  regAt_subtype.mpr ((a.regAt_pt z).prodMk (b.regAt_pt z))
theorem _root_.CategoryTheory.IsPullback.regAt_ptHomeomorph_symm
    (w : Function.Pullback (f.pt : X.pt ℂ → _) g.pt) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k h.ptHomeomorph.symm w := by
  rw [h.regAt_pt_iff]
  refine (regAt_prod (h := fun p => (h.ptHomeomorph (h.ptHomeomorph.symm p)).1)).mp ?_
  exact regAt_subtype_val.congr (.of_forall fun p =>
    congrArg Subtype.val (h.ptHomeomorph.apply_symm_apply p).symm)
end Pullback
namespace Scheme.Hom
variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, IsPullback.ptHomeomorph_val, ← pt.pt_comp,
    pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl
section
variable [AlgebraicGeometry.IsSeparated f]
theorem isSeparatedMap_pt : IsSeparatedMap (f.pt : X.pt ℂ → _) := by
  rw [isSeparatedMap_iff_isClosedEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)
theorem isSeparatedMap_an (w : f ≫ π' = π) : IsSeparatedMap (f.an (s := s) w) :=
  fun x y e => f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x y
    (congrArg Subtype.val e)
public instance t2Space_an (y : Y.pt ℂ) : T2Space (f.An y) where
  t2 x x' := f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x x'
    (x.2.trans x'.2.symm)
end
public instance _root_.AlgebraicGeometry.Scheme.pt.t2Space [Scheme.IsSeparated X] :
    T2Space (X.pt ℂ) where
  t2 x x' := (terminal.from X).isSeparatedMap_pt x x' (pt.ext (Subsingleton.elim ..))
section
variable [IsOpenImmersion (pullback.diagonal f)]
theorem isLocallyInjective_pt : IsLocallyInjective (f.pt : X.pt ℂ → _) := by
  rw [IsLocallyInjective_iff_isOpenEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isOpenEmbedding _).comp (isOpenEmbedding_pt _)
theorem isLocallyInjective_an (w : f ≫ π' = π) : IsLocallyInjective (f.an (s := s) w) := by
  intro x
  obtain ⟨U,hU,hx,h⟩ := f.isLocallyInjective_pt.comp_right continuous_subtype_val
    Subtype.val_injective x
  exact ⟨U,hU,hx,fun _ hx _ hy e => h hx hy (congrArg Subtype.val e)⟩
theorem discreteTopology_an (y : Y.pt ℂ) : DiscreteTopology (f.An y) := by
  rw [discreteTopology_iff_locallyInjective y,
    ← show f.pt ∘ (@Subtype.val _ _ : f.An y → _) = _ from funext (fun x => x.2)]
  exact f.isLocallyInjective_pt.comp_right continuous_subtype_val Subtype.val_injective
end
end Scheme.Hom
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs ===
section
section
noncomputable section
open scoped TensorProduct
open scoped KaehlerDifferential
namespace RingHom
variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}
public def FormalCoord (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallySmooth
public def FormalChart (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallyEtale
public def rdim (f : R →+* A) : ℕ :=
  letI := f.toAlgebra
  Module.finrank A Ω[A⁄R]
end RingHom
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Smooth.Defs ===
section
section
noncomputable section
open CategoryTheory
universe u
namespace AlgebraicGeometry.Scheme.Hom
variable {X S : Scheme.{u}} {ι : Type*}
public def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)
public structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallySmooth
public structure EtaleAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallyEtale
public structure Coord (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalCoord z
public structure Chart (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalChart z
public def rdim (f : X ⟶ S) (x : X) : ℕ :=
  (f.mapOs x).rdim
end AlgebraicGeometry.Scheme.Hom
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic ===
section
section
noncomputable section
namespace RingHom
universe u v w
open Function
variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : A →+* B}
lemma formallyEtale_iff :
    f.FormallyEtale ↔ f.FormallySmooth ∧ f.FormallyUnramified := by
  let := f.toAlgebra
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.trans and_comm
lemma FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth :=
  (formallyEtale_iff.mp hf).1
lemma FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified :=
  (formallyEtale_iff.mp hf).2
lemma FormallyEtale.of_bijective (hf : Bijective f) : f.FormallyEtale :=
  formallyEtale_iff.mpr ⟨.of_bijective hf, .of_surjective hf.2⟩
lemma FormallyEtale.id (R : Type*) [CommRing R] : (RingHom.id R).FormallyEtale :=
  .of_bijective bijective_id
lemma FormallyEtale.localization [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    (algebraMap R A).FormallyEtale :=
  formallyEtale_algebraMap.mpr (.of_isLocalization M)
lemma FormallySmooth.of_comp (hf : f.FormallyUnramified)
    (h : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  algebraize [f, g, g.comp f]
  exact Algebra.FormallySmooth.of_restrictScalars R A B
lemma FormallySmooth.lift (hf : f.FormallySmooth)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  algebraize [f, r, p.comp r]
  let q : B →ₐ[R] C := ⟨p, fun _ ↦ rfl⟩
  let x : A →ₐ[R] C := ⟨a, RingHom.congr_fun h.symm⟩
  let y := Algebra.FormallySmooth.liftOfSurjective x q surj nilp
  exact ⟨y.toRingHom, congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
    x q surj nilp), RingHom.ext y.commutes⟩
lemma FormallyUnramified.ext (hf : f.FormallyUnramified) {p : B →+* C}
    (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f) : a = b := by
  algebraize [f, b.comp f]
  let x : A →ₐ[R] B := ⟨a, RingHom.congr_fun hh⟩
  let y : A →ₐ[R] B := ⟨b, fun _ ↦ rfl⟩
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.lift_unique_of_ringHom p nilp x y h)
lemma FormallySmooth.of_lift (h : ∀ ⦃D : Type max u v⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r) :
    f.FormallySmooth := by
  let := f.toAlgebra
  let P := Algebra.Generators.self R A
  let a := IsScalarTower.toAlgHom R P.Ring A
  let p := a.kerSquareLift
  have surj : Surjective p :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨b, h1, h2⟩ := h p.toRingHom surj sq _ p.comp_algebraMap
  exact Algebra.FormallySmooth.of_split a ⟨b, RingHom.congr_fun h2⟩
    (AlgHom.ext (RingHom.congr_fun h1))
lemma FormallyUnramified.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f → a = b) :
    f.FormallyUnramified := by
  let := f.toAlgebra
  let p := (Algebra.TensorProduct.lmul' R (S := A)).kerSquareLift
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  constructor
  by_contra! hn
  obtain ⟨a, b, ne⟩ := (KaehlerDifferential.endEquiv R A).injective.nontrivial
  exact ne (Subtype.ext (AlgHom.coe_ringHom_injective (h p.toRingHom sq _ _
    (congrArg AlgHom.toRingHom a.2) (congrArg AlgHom.toRingHom b.2)
    (a.1.comp_algebraMap.trans b.1.comp_algebraMap.symm))))
variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial
public def UnramCoord (f : R →+* A) (z : ι → A) : Prop :=
  (eval₂Hom f z).FormallyUnramified
lemma formalChart_iff : f.FormalChart z ↔ f.FormalCoord z ∧ f.UnramCoord z :=
  formallyEtale_iff
lemma FormalChart.formalCoord (h : f.FormalChart z) : f.FormalCoord z :=
  (formalChart_iff.mp h).1
lemma FormalChart.unramCoord (h : f.FormalChart z) : f.UnramCoord z :=
  (formalChart_iff.mp h).2
lemma FormalCoord.formallySmooth (h : f.FormalCoord z) : f.FormallySmooth := by
  have : (eval₂Hom f z).comp (algebraMap R _) = f := RingHom.ext (eval₂Hom_C _ _)
  rw [← this]
  exact .comp (formallySmooth_algebraMap.mpr inferInstance) h
lemma FormalChart.formallySmooth (h : f.FormalChart z) : f.FormallySmooth :=
  h.formalCoord.formallySmooth
lemma FormalCoord.lift (hf : f.FormalCoord z)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨b, hp, hb⟩ := FormallySmooth.lift hf surj nilp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  refine ⟨b, hp, RingHom.ext fun x ↦ ?_, fun i ↦ ?_⟩
  · simpa using RingHom.congr_fun hb (MvPolynomial.C x)
  · simpa using RingHom.congr_fun hb (X i)
lemma UnramCoord.ext (hf : f.UnramCoord z)
    {p : B →+* C} (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  FormallyUnramified.ext hf nilp h (by rw [comp_eval₂Hom, comp_eval₂Hom, hh, funext hz])
lemma FormalCoord.of_lift (h : ∀ ⦃D : Type max u v w⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  refine FormallySmooth.of_lift fun D _ p surj sq r hr ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq (r.comp MvPolynomial.C)
    (by rw [← RingHom.comp_assoc, hr]; exact RingHom.ext (eval₂Hom_C _ _))
    (fun i ↦ r (X i)) (fun i ↦ by simpa using RingHom.congr_fun hr (X i))
  refine ⟨b, hp, ringHom_ext (fun x ↦ ?_) (fun i ↦ ?_)⟩
  · rw [RingHom.comp_apply, eval₂Hom_C]
    exact RingHom.congr_fun hb x
  · simpa using hz i
lemma UnramCoord.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f →
    (∀ i, a (z i) = b (z i)) → a = b) :
    f.UnramCoord z :=
  FormallyUnramified.of_ext fun _ _ p sq a b ha hb hab ↦ h p sq a b ha hb
    (RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hab (MvPolynomial.C x))
    (fun i ↦ by simpa using RingHom.congr_fun hab (X i))
lemma FormalCoord.restrict (h : f.FormalCoord z) {e : κ → ι} (he : Injective e) :
    f.FormalCoord (z ∘ e) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  choose w hw using fun i ↦ surj (z i)
  obtain ⟨b, hp, hb, hz⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr (extend e v w) (by
    intro i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact hv j
    · rw [extend_apply' _ _ _ hi]
      exact hw i)
  exact ⟨b, hp, hb, fun j ↦ (hz (e j)).trans (he.extend_apply _ _ _)⟩
lemma UnramCoord.mono (h : f.UnramCoord z) {w : κ → A}
    (hw : Set.range z ⊆ Set.range w) : f.UnramCoord w := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab fun i ↦ ?_
  obtain ⟨j, hj⟩ := hw ⟨i, rfl⟩
  rw [← hj, he]
lemma FormalChart.reindex (h : f.FormalChart z) (e : κ ≃ ι) :
    f.FormalChart (z ∘ e) :=
  formalChart_iff.mpr ⟨h.formalCoord.restrict e.injective, h.unramCoord.mono
    (by rw [e.surjective.range_comp])⟩
lemma formalCoord_empty [IsEmpty ι] : f.FormalCoord z ↔ f.FormallySmooth := by
  refine ⟨FormalCoord.formallySmooth, fun h ↦ FormalCoord.of_lift fun D _ p surj sq r hr v hv ↦ ?_⟩
  obtain ⟨b, hp, hb⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr
  exact ⟨b, hp, hb, isEmptyElim⟩
lemma FormallyUnramified.unramCoord (h : f.FormallyUnramified) (z : ι → A) : f.UnramCoord z :=
  UnramCoord.of_ext fun _ _ _ sq _ _ ha hb hab _ ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab
lemma unramCoord_empty [IsEmpty ι] : f.UnramCoord z ↔ f.FormallyUnramified :=
  ⟨fun h ↦ .of_ext fun _ _ _ sq _ _ ha hb hab ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab isEmptyElim,
   fun h ↦ h.unramCoord _⟩
lemma formalChart_empty [IsEmpty ι] : f.FormalChart z ↔ f.FormallyEtale := by
  rw [formalChart_iff, formallyEtale_iff, formalCoord_empty, unramCoord_empty]
lemma formalChart_X (R ι : Type*) [CommRing R] :
    (algebraMap R (MvPolynomial ι R)).FormalChart X := by
  have : eval₂Hom (algebraMap R (MvPolynomial ι R)) X = RingHom.id _ :=
    ringHom_ext (fun x ↦ eval₂Hom_C _ _ x) (by simp)
  rw [FormalChart, this]
  exact .id _
lemma FormalCoord.comp (hf : f.FormalCoord z) (hg : g.FormalCoord t) :
    (g.comp f).FormalCoord (Sum.elim (g ∘ z) t) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, ha, ha', hz⟩ := hf.lift surj ⟨2, sq⟩ hr (v ∘ Sum.inl) (fun i ↦ hv (.inl i))
  obtain ⟨b, hp, hb, ht⟩ := hg.lift surj ⟨2, sq⟩ (a := RingHom.id _) ha
    (v ∘ Sum.inr) (fun j ↦ hv (.inr j))
  refine ⟨b, hp, by rw [← RingHom.comp_assoc, hb, ha'], fun i ↦ ?_⟩
  cases i with
  | inl i => exact (RingHom.congr_fun hb (z i)).trans (hz i)
  | inr j => exact ht j
lemma UnramCoord.comp (hf : f.UnramCoord z) (hg : g.UnramCoord t) :
    (g.comp f).UnramCoord (Sum.elim (g ∘ z) t) := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ ?_
  refine hg.ext ⟨2, sq⟩ (ha.trans hb.symm) ?_ (fun j ↦ he (.inr j))
  exact hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb])
    hab (fun i ↦ he (.inl i))
lemma FormalChart.comp (hf : f.FormalChart z) (hg : g.FormalChart t) :
    (g.comp f).FormalChart (Sum.elim (g ∘ z) t) :=
  formalChart_iff.mpr ⟨hf.formalCoord.comp hg.formalCoord, hf.unramCoord.comp hg.unramCoord⟩
lemma FormalCoord.postcomp (hf : f.FormalCoord z) (hg : g.FormallySmooth) :
    (g.comp f).FormalCoord (g ∘ z) := by
  unfold FormalCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallySmooth
  rw [← comp_eval₂Hom]
  exact .comp hf hg
lemma UnramCoord.postcomp (hf : f.UnramCoord z) (hg : g.FormallyUnramified) :
    (g.comp f).UnramCoord (g ∘ z) := by
  unfold UnramCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyUnramified
  rw [← comp_eval₂Hom]
  exact .comp hf hg
lemma FormalChart.postcomp (hf : f.FormalChart z) (hg : g.FormallyEtale) :
    (g.comp f).FormalChart (g ∘ z) := by
  unfold FormalChart
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyEtale
  rw [← comp_eval₂Hom]
  exact .comp hf hg
lemma FormalCoord.precomp (hg : g.FormalCoord t) (hf : f.FormallySmooth) :
    (g.comp f).FormalCoord t :=
  ((formalCoord_empty (z := Empty.elim)).mpr hf |>.comp hg).restrict Sum.inr_injective
lemma UnramCoord.precomp (hg : g.UnramCoord t) (hf : f.FormallyUnramified) :
    (g.comp f).UnramCoord t := by
  apply ((hf.unramCoord Empty.elim).comp hg).mono
  rintro _ ⟨(_|i), rfl⟩
  · contradiction
  · exact ⟨i, rfl⟩
lemma FormalChart.precomp (hg : g.FormalChart t) (hf : f.FormallyEtale) :
    (g.comp f).FormalChart t :=
  formalChart_iff.mpr ⟨hg.formalCoord.precomp hf.formallySmooth,
    hg.unramCoord.precomp hf.formallyUnramified⟩
lemma FormalCoord.of_comp (h : (g.comp f).FormalCoord (Sum.elim (g ∘ z) t))
    (hf : f.UnramCoord z) : g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) (Sum.elim (r ∘ z) v)
    (Sum.rec (fun i ↦ RingHom.congr_fun hr (z i)) hv)
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl)
    hb (fun i ↦ ht (.inl i)), fun j ↦ ht (.inr j)⟩
lemma UnramCoord.of_comp (h : (g.comp f).UnramCoord (Sum.elim (g ∘ z) t)) :
    g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc])
    (Sum.rec (fun i ↦ RingHom.congr_fun hab (z i)) he)
lemma FormalChart.of_comp (h : (g.comp f).FormalChart (Sum.elim (g ∘ z) t))
    (hf : f.UnramCoord z) : g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_comp hf, h.unramCoord.of_comp⟩
lemma FormalCoord.of_precomp (h : (g.comp f).FormalCoord t) (hf : f.FormallyUnramified) :
    g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) v hv
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl) hb, ht⟩
lemma UnramCoord.of_precomp (h : (g.comp f).UnramCoord t) : g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc]) he
lemma FormalChart.of_precomp (h : (g.comp f).FormalChart t) (hf : f.FormallyUnramified) :
    g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_precomp hf, h.unramCoord.of_precomp⟩
lemma FormalCoord.formallySmooth_of_comp (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallySmooth :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)
lemma UnramCoord.formallyUnramified_of_comp (h : (g.comp f).UnramCoord (g ∘ z)) :
    g.FormallyUnramified :=
  .of_comp (f := eval₂Hom f z) (by rw [comp_eval₂Hom]; exact h)
lemma FormalChart.formallyEtale_of_comp (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallyEtale :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)
section Quotient
variable {w : κ → A}
lemma FormalCoord.quotient (h : f.FormalCoord (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalCoord (g ∘ w) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  have hz (i) : g (z i) = 0 :=
    show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨a, hp, hr', he⟩ := h.lift surj ⟨2, sq⟩ hr (Sum.elim 0 v)
    (Sum.rec (fun i ↦ (map_zero p).trans (hz i).symm) hv)
  have ha : ker g ≤ ker a := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact he (.inl i)
  let b := g.liftOfSurjective hg ⟨a, ha⟩
  have hb : b.comp g = a := g.liftOfSurjective_comp ..
  exact ⟨b, (RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, hb, hp]; rfl),
    by rw [← RingHom.comp_assoc, hb, hr'], fun j ↦
      (RingHom.congr_fun hb (w j)).trans (he (.inr j))⟩
lemma UnramCoord.quotient (h : f.UnramCoord (Sum.elim z w))
    (hg : g.FormallyUnramified) (hz : ∀ i, g (z i) = 0) :
    (g.comp f).UnramCoord (g ∘ w) := by
  refine of_ext fun D _ p sq a b ha hb hab hw ↦ ?_
  refine (h.postcomp hg).ext ⟨2, sq⟩ (ha.trans hb.symm) hab (Sum.rec (fun i ↦ ?_) hw)
  simp [hz]
lemma FormalChart.quotient (h : f.FormalChart (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalChart (g ∘ w) :=
  formalChart_iff.mpr ⟨h.formalCoord.quotient hg hk, h.unramCoord.quotient (.of_surjective hg)
    fun i ↦ show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩⟩
lemma FormalCoord.formallySmooth_quotient (h : f.FormalCoord z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallySmooth := by
  have hh : f.FormalCoord (Sum.elim z Empty.elim) := by
    convert h.restrict (Equiv.sumEmpty ι Empty).injective using 1
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalCoord_empty.mp (hh.quotient hg hk)
lemma FormalCoord.quotient_set (h : f.FormalCoord z) {s : Set ι}
    (hg : Surjective g) (hk : ker g = Ideal.span (z '' s)) :
    (g.comp f).FormalCoord (fun i : ↥(sᶜ) ↦ g (z i)) := by
  classical
  have hh : f.FormalCoord (Sum.elim (s.domRestrict z) (sᶜ.domRestrict z)) := by
    convert h.restrict (Equiv.Set.sumCompl s).injective using 1
    exact funext (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact hh.quotient hg (by rw [Set.range_domRestrict, hk])
lemma FormalChart.formallyEtale_quotient (h : f.FormalChart z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallyEtale := by
  have hh : f.FormalChart (Sum.elim z Empty.elim) := by
    convert h.reindex (Equiv.sumEmpty ι Empty) using 1
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalChart_empty.mp (hh.quotient hg hk)
lemma FormalChart.quotient_set (h : f.FormalChart z) {s : Set ι}
    (hg : Surjective g) (hk : ker g = Ideal.span (z '' s)) :
    (g.comp f).FormalChart (fun i : ↥(sᶜ) ↦ g (z i)) := by
  classical
  have hh : f.FormalChart (Sum.elim (s.domRestrict z) (sᶜ.domRestrict z)) := by
    convert h.reindex (Equiv.Set.sumCompl s) using 1
    exact funext (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact hh.quotient hg (by rw [Set.range_domRestrict, hk])
end Quotient
section BaseChange
variable {S : Type*} [CommRing S] [Algebra R S] [Algebra R A]
  [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R S B] [IsScalarTower R A B]
lemma _root_.Algebra.IsPushout.exists_ringHom (H : Algebra.IsPushout R S A B)
    {a : S →+* C} {b : A →+* C} (hab : a.comp (algebraMap R S) = b.comp (algebraMap R A)) :
    ∃ c : B →+* C, c.comp (algebraMap S B) = a ∧ c.comp (algebraMap A B) = b := by
  let := (a.comp (algebraMap R S)).toAlgebra
  let x : S →ₐ[R] C := ⟨a, fun _ ↦ rfl⟩
  let y : A →ₐ[R] C := ⟨b, RingHom.congr_fun hab.symm⟩
  have h : ∀ i j, x i * y j = y j * x i := fun _ _ ↦ mul_comm ..
  exact ⟨(Algebra.pushoutDesc B x y h).toRingHom,
    RingHom.ext (Algebra.pushoutDesc_left B x y h), RingHom.ext (Algebra.pushoutDesc_right B x y h)⟩
lemma _root_.Algebra.IsPushout.ringHom_ext (H : Algebra.IsPushout R S A B)
    {a b : B →+* C} (h : a.comp (algebraMap S B) = b.comp (algebraMap S B))
    (h' : a.comp (algebraMap A B) = b.comp (algebraMap A B)) : a = b := by
  let := (b.comp (algebraMap R B)).toAlgebra
  have he : a.comp (algebraMap R B) = b.comp (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, h, RingHom.comp_assoc]
  let x : B →ₐ[R] C := ⟨a, RingHom.congr_fun he⟩
  let y : B →ₐ[R] C := ⟨b, fun _ ↦ rfl⟩
  have e : x = y := Algebra.IsPushout.algHom_ext (S := S) (R' := A) B
    (AlgHom.ext (RingHom.congr_fun h')) (AlgHom.ext (RingHom.congr_fun h))
  exact congrArg AlgHom.toRingHom e
lemma FormalCoord.baseChange (h : (algebraMap R A).FormalCoord z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).FormalCoord (algebraMap A B ∘ z) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, hp, ha, hz⟩ := h.lift surj ⟨2, sq⟩ (a := algebraMap A B)
    (r := r.comp (algebraMap R S))
    (by rw [← RingHom.comp_assoc, hr, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]) v hv
  obtain ⟨b, hb, hb'⟩ := H.exists_ringHom ha.symm
  refine ⟨b, H.ringHom_ext ?_ ?_, hb, fun i ↦
    (RingHom.congr_fun hb' (z i)).trans (hz i)⟩
  · rw [RingHom.comp_assoc, hb, hr]; rfl
  · rw [RingHom.comp_assoc, hb', hp]; rfl
lemma UnramCoord.baseChange (h : (algebraMap R A).UnramCoord z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).UnramCoord (algebraMap A B ∘ z) := by
  refine of_ext fun D _ p sq a b ha hb hab hz ↦ H.ringHom_ext hab
    (h.ext ⟨2, sq⟩ ?_ ?_ hz)
  · rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb]
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, hab, RingHom.comp_assoc]
lemma FormalChart.baseChange (h : (algebraMap R A).FormalChart z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).FormalChart (algebraMap A B ∘ z) :=
  formalChart_iff.mpr ⟨h.formalCoord.baseChange H, h.unramCoord.baseChange H⟩
end BaseChange
end RingHom
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Smooth.Basic ===
section
section
noncomputable section
open CategoryTheory Filter Topology
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
lemma locallyOfFinitePresentation_of_comp_ft (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    ((RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left)).mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show g (f x) ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ g ⁻¹ᵁ U from hxU)
  obtain ⟨W, hW, hxW, leW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ V from hxV)
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hxW, leW,
    RingHom.FinitePresentation.of_comp_finiteType _ ?_ (g.finiteType_appLE hU hV leV)⟩
  rw [← CommRingCat.hom_comp]
  erw [f.appLE_comp_appLE]
  exact (f ≫ g).finitePresentation_appLE hU hW _
namespace Scheme.Hom
variable {x : X}
lemma fpAt (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) : f.FPAt x :=
  ⟨⊤, trivial, inferInstance⟩
lemma fp_iff_forall_fpAt : LocallyOfFinitePresentation f ↔ ∀ x, f.FPAt x := by
  refine ⟨fun _ ↦ fpAt f, fun h ↦ ?_⟩
  choose U hx hU using h
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := (@LocallyOfFinitePresentation : MorphismProperty Scheme)) U
    (top_le_iff.mp ?_) hU
  exact fun x _ ↦ le_iSup U x (hx x)
lemma FPAt.eventually (h : f.FPAt x) : ∀ᶠ y in 𝓝 x, f.FPAt y := by
  obtain ⟨U, hx, hU⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun y hy ↦ ⟨U, hy, hU⟩
lemma FPAt.shrink (h : f.FPAt x) {U : X.Opens} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ LocallyOfFinitePresentation (V.ι ≫ f) := by
  obtain ⟨V, hxV, hV⟩ := h
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  rw [← X.homOfLE_ι (inf_le_right (a := U) (b := V)), Category.assoc]
  infer_instance
lemma FPAt.comp (hf : f.FPAt x) (hg : g.FPAt (f x)) : (f ≫ g).FPAt x := by
  obtain ⟨U, hx, hU⟩ := hg
  obtain ⟨V, leV, hxV, hV⟩ := hf.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  have : LocallyOfFinitePresentation (f.resLE U V leV ≫ U.ι) := by rwa [f.resLE_comp_ι]
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) U.ι
  refine ⟨V, hxV, ?_⟩
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc]
  infer_instance
lemma FPAt.of_comp_ft (h : (f ≫ g).FPAt x) {U : Y.Opens} (hx : f x ∈ U)
    [LocallyOfFiniteType (U.ι ≫ g)] : f.FPAt x := by
  obtain ⟨V, leV, hxV, hV⟩ := h.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc] at hV
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) (U.ι ≫ g)
  refine ⟨V, hxV, ?_⟩
  rw [← f.resLE_comp_ι leV]
  infer_instance
lemma FPAt.of_comp (h : (f ≫ g).FPAt x) (hg : g.FPAt (f x)) : f.FPAt x :=
  let ⟨_U, hx, _hU⟩ := hg
  h.of_comp_ft hx
lemma FPAt.of_open (h : (f ≫ g).FPAt x) [IsOpenImmersion f] : g.FPAt (f x) := by
  obtain ⟨U, hx, hU⟩ := h
  rw [← Category.assoc] at hU
  refine ⟨(U.ι ≫ f).opensRange, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rw [← isoOpensRange_inv_comp, Category.assoc]
  infer_instance
variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}
lemma FPAt.baseChange (sq : IsPullback i f' f j) (hf : f.FPAt (i x')) :
    f'.FPAt x' := by
  obtain ⟨U, hx, hU⟩ := hf
  exact ⟨i ⁻¹ᵁ U, hx, MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU⟩
lemma smoothAt (f : X ⟶ Y) [Smooth f] (x : X) : f.SmoothAt x :=
  ⟨f.fpAt x, mem_smoothLocus.mp ((f.smoothLocus_eq_top).ge (show x ∈ (⊤ : X.Opens) from trivial))⟩
lemma etaleAt (f : X ⟶ Y) [AlgebraicGeometry.Etale f] (x : X) : f.EtaleAt x :=
  ⟨f.fpAt x, RingHom.formallyEtale_iff.mpr
    ⟨(f.smoothAt x).formal, FormallyUnramified.stalkMap _ _⟩⟩
lemma EtaleAt.smoothAt (h : f.EtaleAt x) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩
lemma smooth_iff_forall_smoothAt : Smooth f ↔ ∀ x, f.SmoothAt x := by
  refine ⟨fun _ ↦ f.smoothAt, fun h ↦ ?_⟩
  have := fp_iff_forall_fpAt.mpr (fun x ↦ (h x).fpAt)
  exact smoothLocus_eq_top_iff.mp (top_le_iff.mp fun x _ ↦ mem_smoothLocus.mpr (h x).formal)
variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}
lemma Coord.smoothAt (h : f.Coord x z) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩
lemma Chart.coord (h : f.Chart x z) : f.Coord x z :=
  ⟨h.fpAt, h.formal.formalCoord⟩
lemma Chart.smoothAt (h : f.Chart x z) : f.SmoothAt x :=
  h.coord.smoothAt
lemma Coord.restrict (h : f.Coord x z) {e : κ → ι} (he : Function.Injective e) :
    f.Coord x (z ∘ e) :=
  ⟨h.fpAt, h.formal.restrict he⟩
lemma Chart.reindex (h : f.Chart x z) (e : κ ≃ ι) : f.Chart x (z ∘ e) :=
  ⟨h.fpAt, h.formal.reindex e⟩
lemma coord_empty [IsEmpty ι] : f.Coord x z ↔ f.SmoothAt x :=
  ⟨Coord.smoothAt, fun h ↦ ⟨h.fpAt, RingHom.formalCoord_empty.mpr h.formal⟩⟩
lemma chart_empty [IsEmpty ι] : f.Chart x z ↔ f.EtaleAt x :=
  ⟨fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mp h.formal⟩,
   fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mpr h.formal⟩⟩
lemma SmoothAt.comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).SmoothAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma SmoothAt.of_comp (h : (f ≫ g).SmoothAt x) (hg : g.EtaleAt (f x)) :
    f.SmoothAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩
lemma Coord.comp (hf : f.Coord x z) (hg : g.Coord (f x) t) :
    (f ≫ g).Coord x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma Coord.postcomp (hf : f.Coord x z) (hg : g.SmoothAt (f x)) :
    (f ≫ g).Coord x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩
lemma Coord.precomp (hg : g.Coord (f x) t) (hf : f.SmoothAt x) :
    (f ≫ g).Coord x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩
lemma Coord.of_comp (h : (f ≫ g).Coord x (Sum.elim (f.mapOs x ∘ t) z))
    (hg : g.Chart (f x) t) : f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_comp hg.formal.unramCoord⟩
lemma Coord.of_postcomp (h : (f ≫ g).Coord x z) (hg : g.EtaleAt (f x)) :
    f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩
lemma Coord.smoothAt_of_comp (h : (f ≫ g).Coord x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.SmoothAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallySmooth_of_comp hg.formal.unramCoord⟩
lemma EtaleAt.comp (hf : f.EtaleAt x) (hg : g.EtaleAt (f x)) :
    (f ≫ g).EtaleAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma EtaleAt.of_comp (h : (f ≫ g).EtaleAt x) (hg : g.EtaleAt (f x)) :
    f.EtaleAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩
lemma Chart.comp (hf : f.Chart x z) (hg : g.Chart (f x) t) :
    (f ≫ g).Chart x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma Chart.postcomp (hf : f.Chart x z) (hg : g.EtaleAt (f x)) :
    (f ≫ g).Chart x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩
lemma Chart.precomp (hg : g.Chart (f x) t) (hf : f.EtaleAt x) :
    (f ≫ g).Chart x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩
lemma Chart.of_comp (h : (f ≫ g).Chart x (Sum.elim (f.mapOs x ∘ t) z))
    (hg : g.Chart (f x) t) : f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_comp hg.formal.unramCoord⟩
lemma Chart.of_postcomp (h : (f ≫ g).Chart x z) (hg : g.EtaleAt (f x)) :
    f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩
lemma Chart.etaleAt_of_comp (h : (f ≫ g).Chart x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.EtaleAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallyEtale_of_comp hg.formal.unramCoord⟩
section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  {a : R →+* A} {b : A →+* B} {w : ι → A}
lemma _root_.RingHom.FormalCoord.of_postcomp_bijective
    (h : (b.comp a).FormalCoord (b ∘ w)) (hb : Function.Bijective b) : a.FormalCoord w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)
lemma _root_.RingHom.FormalChart.of_postcomp_bijective
    (h : (b.comp a).FormalChart (b ∘ w)) (hb : Function.Bijective b) : a.FormalChart w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)
end
private lemma bijective_stalk_open (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)
lemma Coord.of_open (h : (f ≫ g).Coord x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Coord (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩
lemma SmoothAt.of_open (h : (f ≫ g).SmoothAt x) [IsOpenImmersion f] :
    g.SmoothAt (f x) :=
  (coord_empty (z := Empty.elim)).mp (Coord.of_open (coord_empty.mpr h))
lemma Chart.of_open (h : (f ≫ g).Chart x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Chart (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩
lemma EtaleAt.of_open (h : (f ≫ g).EtaleAt x) [IsOpenImmersion f] :
    g.EtaleAt (f x) :=
  (chart_empty (z := Empty.elim)).mp (Chart.of_open (chart_empty.mpr h))
lemma SmoothAt.eventually (h : f.SmoothAt x) : ∀ᶠ y in 𝓝 x, f.SmoothAt y := by
  obtain ⟨U, hx, hU⟩ := h.fpAt
  let a : U := ⟨x, hx⟩
  have ha : a ∈ (U.ι ≫ f).smoothLocus :=
    mem_smoothLocus.mpr (((U.ι.smoothAt a).comp h).formal)
  have hop := U.ι.isOpenEmbedding.isOpenMap _ (U.ι ≫ f).smoothLocus.isOpen
  apply mem_of_superset (hop.mem_nhds (show x ∈ _ from ⟨a, ha, rfl⟩))
  rintro _ ⟨y, hy, rfl⟩
  exact SmoothAt.of_open ⟨Hom.fpAt _ _, mem_smoothLocus.mp hy⟩
lemma SmoothAt.nhds (h : f.SmoothAt x) : ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, smooth_iff_forall_smoothAt.mpr fun y ↦
    (smoothAt _ y).comp (hU y.property)⟩
lemma SmoothAt.baseChange (sq : IsPullback i f' f j) (hf : f.SmoothAt (i x')) :
    f'.SmoothAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : Smooth ((i ⁻¹ᵁ U).ι ≫ f') := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (smoothAt ((i ⁻¹ᵁ U).ι ≫ f') ⟨x', hx⟩).of_open
section affine
variable {U : Y.Opens} {V : X.Opens}
lemma _root_.AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs
    (hV : IsAffineOpen V) (hx : x ∈ V) : (X.germOs V x hx).FormallyEtale := by
  let := (X.germOs V x hx).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  exact RingHom.FormallyEtale.localization (R := Γ(X, V)) (A := X.Os x)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
lemma comp_germOs_appLE (f : X ⟶ Y) (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    (f.mapOs x).comp (Y.germOs U (f x) (e hx)) =
      (X.germOs V x hx).comp (f.appLE U V e).hom :=
  RingHom.ext fun a ↦ (f.mapOs_germOs _ _ _ _).trans
    (X.germOs_res (CategoryTheory.homOfLE e) x hx (f.app U a)).symm
lemma exists_affine_pair_nhds (f : X ⟶ Y) (x : X) :
    ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧
      V ≤ f ⁻¹ᵁ U ∧ x ∈ V := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U from hx)
  exact ⟨U, V, hU, hV, e, hxV⟩
lemma formallyUnramified_mapOs_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V e).hom.toAlgebra
    (f.mapOs x).FormallyUnramified ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.unramifiedLocus Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V e).hom.toAlgebra
  let := (X.germOs V x hx).toAlgebra
  let := ((X.germOs V x hx).comp (f.appLE U V e).hom).toAlgebra
  let p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (X.Os x) p := hV.isLocalization_stalk ⟨x, hx⟩
  have : IsScalarTower Γ(Y, U) Γ(X, V) (X.Os x) := .of_algebraMap_eq' rfl
  refine Iff.trans (b := ((f.mapOs x).comp (Y.germOs U (f x) (e hx))).FormallyUnramified)
    ⟨(hU.formallyEtale_germOs _).formallyUnramified.comp, .of_comp⟩ ?_
  rw [comp_germOs_appLE f e hx]
  exact Algebra.FormallyUnramified.iff_of_equiv ((IsLocalization.algEquiv
    p.primeCompl (X.Os x) (Localization.AtPrime p)).restrictScalars Γ(Y, U))
lemma formallyUnramified_iff_forall_mapOs :
    FormallyUnramified f ↔ ∀ x, (f.mapOs x).FormallyUnramified := by
  refine ⟨fun _ x ↦ FormallyUnramified.stalkMap _ _, fun h ↦
    ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
  let := (f.appLE U V e).hom.toAlgebra
  refine Algebra.formallyUnramified_iff_forall.mpr fun q ↦ ?_
  have hs : Function.Surjective hV.primeIdealOf := fun q ↦
    ⟨hV.isoSpec.inv q, congrArg (fun (g : Spec Γ(X,V) ⟶ Spec Γ(X,V)) ↦ g q) hV.isoSpec.inv_hom_id⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hs q
  exact (formallyUnramified_mapOs_iff hU hV e hx).mp (h x)
lemma eventually_formallyUnramified_mapOs [LocallyOfFiniteType f]
    (h : (f.mapOs x).FormallyUnramified) :
    ∀ᶠ y in 𝓝 x, (f.mapOs y).FormallyUnramified := by
  obtain ⟨U, V, hU, hV, e, hx⟩ := f.exists_affine_pair_nhds x
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  have op : IsOpen (hV.primeIdealOf ⁻¹' Algebra.unramifiedLocus Γ(Y, U) Γ(X, V)) :=
    Algebra.isOpen_unramifiedLocus.preimage hV.isoSpec.hom.continuous
  apply mem_of_superset ((V.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds
    ⟨⟨x, hx⟩, (formallyUnramified_mapOs_iff hU hV e hx).mp h, rfl⟩)
  rintro _ ⟨⟨y, hy⟩, h', rfl⟩
  exact (formallyUnramified_mapOs_iff hU hV e hy).mpr h'
end affine
lemma etaleAt_iff :
    f.EtaleAt x ↔ f.SmoothAt x ∧ (f.mapOs x).FormallyUnramified :=
  ⟨fun h ↦ ⟨h.smoothAt, h.formal.formallyUnramified⟩,
    fun ⟨s, u⟩ ↦ ⟨s.fpAt, RingHom.formallyEtale_iff.mpr ⟨s.formal, u⟩⟩⟩
lemma etale_iff_forall_etaleAt : AlgebraicGeometry.Etale f ↔ ∀ x, f.EtaleAt x := by
  refine ⟨fun _ ↦ f.etaleAt, fun h ↦ ?_⟩
  have := smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt)
  have := formallyUnramified_iff_forall_mapOs.mpr (fun x ↦ (h x).formal.formallyUnramified)
  exact AlgebraicGeometry.Etale.of_formallyUnramified_of_flat _
lemma EtaleAt.eventually (h : f.EtaleAt x) : ∀ᶠ y in 𝓝 x, f.EtaleAt y := by
  obtain ⟨U, hx, hU⟩ := h.smoothAt.nhds
  let y : (U : Scheme) := ⟨x, hx⟩
  have atU := ((U.ι.etaleAt y).comp h).formal.formallyUnramified
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp (eventually_formallyUnramified_mapOs atU)
  apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact EtaleAt.of_open (etaleAt_iff.mpr ⟨Hom.smoothAt _ y, hV hy⟩)
lemma EtaleAt.nhds (h : f.EtaleAt x) :
    ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.Etale (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, etale_iff_forall_etaleAt.mpr fun y ↦
    (etaleAt _ y).comp (hU y.property)⟩
lemma EtaleAt.baseChange (sq : IsPullback i f' f j) (hf : f.EtaleAt (i x')) :
    f'.EtaleAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : AlgebraicGeometry.Etale ((i ⁻¹ᵁ U).ι ≫ f') :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (etaleAt ((i ⁻¹ᵁ U).ι ≫ f') ⟨x', hx⟩).of_open
lemma FPAt.essFiniteType (h : f.FPAt x) : (f.mapOs x).EssFiniteType := by
  obtain ⟨U, hx, hU⟩ := h
  let y : (U : Scheme) := ⟨x, hx⟩
  have : IsIso (U.ι.stalkMap y) := inferInstance
  refine (RingHom.EssFiniteType.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι y)) (U.ι.stalkMap y)).mp ?_
  have : ((U.ι ≫ f).mapOs y).EssFiniteType := LocallyOfFiniteType.stalkMap _ _
  rw [comp_mapOs] at this
  exact this
lemma SmoothAt.flat (h : f.SmoothAt x) : (f.mapOs x).Flat := by
  obtain ⟨U, hx, hU⟩ := h.nhds
  let y : (U : Scheme) := ⟨x, hx⟩
  have : IsIso (U.ι.stalkMap y) := inferInstance
  refine (RingHom.Flat.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι y)) (U.ι.stalkMap y)).mp ?_
  have : ((U.ι ≫ f).mapOs y).Flat := Flat.stalkMap _ _
  rw [comp_mapOs] at this
  exact this
end Scheme.Hom
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.SmoothLift ===
section
section
noncomputable section
open CategoryTheory Filter Topology
universe u
namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} {f : X ⟶ Y}
theorem SmoothAt.exists_affine_pair {x : X} (h : f.SmoothAt x) :
    ∃ (R S : Type u) (_ : CommRing R) (_ : CommRing S)
      (i : Sp R ⟶ Y) (_ : IsOpenImmersion i)
      (j : Sp S ⟶ X) (_ : IsOpenImmersion j)
      (g : R →+* S),
      x ∈ Set.range j ∧ Sp.map g ≫ i = j ≫ f ∧ g.Smooth := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨W,hW,oW,hxW⟩ := mem_nhds_iff.mp h.eventually
  obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U ⊓ (⟨W,oW⟩ : X.Opens) from ⟨hxU,hxW⟩)
  have e := hU.SpecMap_appLE_fromSpec f hV (hVW.trans inf_le_left)
  refine ⟨Γ(Y,U), Γ(X,V), inferInstance, inferInstance, hU.fromSpec,inferInstance,
    hV.fromSpec,inferInstance,(f.appLE U V (hVW.trans inf_le_left)).hom,
    hV.range_fromSpec.ge hxV,e, (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ?_⟩
  rw [smooth_iff_forall_smoothAt]
  intro z
  refine .of_comp ?_ (etaleAt hU.fromSpec _)
  rw [e]
  exact (smoothAt hV.fromSpec z).comp (hW (hVW (hV.range_fromSpec.le ⟨z,rfl⟩)).2)
end AlgebraicGeometry.Scheme.Hom
open IsLocalRing in
theorem RingHom.Smooth.exists_lift_henselian {R S A k : Type*}
    [CommRing R] [CommRing S] [CommRing A] [HenselianLocalRing A] [Field k]
    {f : R →+* S} (h : f.Smooth)
    {p : A →+* k} [IsLocalHom p] (hp : Function.Surjective p)
    {x : S →+* k} {y : R →+* A} (he : x.comp f = p.comp y) :
    ∃ z : S →+* A, p.comp z = x ∧ z.comp f = y := by
  let := f.toAlgebra
  let := y.toAlgebra
  have : Algebra.Smooth R S := h
  have hpres (a : A) : ResidueField.lift p (residue A a) = p a := rfl
  let e := RingEquiv.ofBijective (ResidueField.lift p)
    ⟨(ResidueField.lift p).injective, fun z => by
      obtain ⟨a,rfl⟩ := hp z; exact ⟨_,hpres a⟩⟩
  have hc (r : R) : e (algebraMap R (ResidueField A) r) = x (f r) :=
    DFunLike.congr_fun he.symm r
  obtain ⟨g,hg⟩ := OAI.NumberTheory.Transcendence.Hensel.smooth_lift (A := R)
    (.mk (e.symm.toRingHom.comp x) (fun r => e.symm_apply_eq.mpr (hc r).symm))
  exact ⟨g.toRingHom, RingHom.ext fun s =>
    (e.eq_symm_apply.mp (hg s)), g.comp_algebraMap⟩
namespace AlgebraicGeometry.Scheme.Hom
theorem SmoothAt.exists_lift_henselian
    {X Y : Scheme.{u}} {A k : Type u} [CommRing A] [HenselianLocalRing A] [Field k]
    {f : X ⟶ Y} {x : X.pt k} (h : f.SmoothAt x.support)
    {p : A →+* k} [IsLocalHom p] (hp : Function.Surjective p)
    {y : Y.pt A} (he : f.pt x = y.map p) :
    ∃ z : X.pt A, z.map p = x ∧ f.pt z = y := by
  obtain ⟨R,S,_,_,i,_,j,_,g,hx,e,hg⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp] at he
  have hy : y.support ∈ Set.range i := by
    rw [← y.support_map p, ← he, pt.support_pt]
    exact Set.mem_range_self _
  obtain ⟨y,rfl⟩ : ∃ y', i.pt y' = y := ⟨_, y.pt_lift i hy⟩
  rw [← pt.pt_map] at he
  obtain ⟨z,hz,hg⟩ := hg.exists_lift_henselian hp
    (x := x.toRingHom) (y := y.toRingHom) (by
      simpa [Sp.map_pt] using congrArg (·.toRingHom) (i.pt_injective he))
  refine ⟨j.pt (Sp.pt z), ?_, ?_⟩
  · rw [← pt.pt_map, Sp.pt_map, hz, Sp.pt_toRingHom]
  · rw [← pt.pt_comp, ← e, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt, hg, Sp.pt_toRingHom]
end AlgebraicGeometry.Scheme.Hom
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.HolRing ===
section
section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Transcendence.Analytic
public class HolRing (A : Type*) [CommRing A] [Algebra ℂ A] where
  value : A →ₐ[ℂ] ℂ
  op {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) : A
  op_undefined {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : ¬AnalyticAt ℂ f (value ∘ v)) :
    op f v = 0
  value_op {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) :
    value (op f v) = f (value ∘ v)
  op_congr {ι : Type} [Fintype ι] {f g} {v : ι → A}
      (h : f =ᶠ[𝓝 (value ∘ v)] g) : op f v = op g v
  op_const {ι : Type} [Fintype ι] (c : ℂ) (v : ι → A) :
    op (fun _ => c) v = algebraMap ℂ A c
  op_coord {ι : Type} [Fintype ι] (i : ι) (v : ι → A) :
    op (fun z => z i) v = v i
  op_add {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z + g z) v = op f v + op g v
  op_mul {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z * g z) v = op f v * op g v
  op_comp {ι κ : Type} [Fintype ι] [Fintype κ]
      {f : (κ → ℂ) → ℂ} {g : (ι → ℂ) → (κ → ℂ)} {v : ι → A}
      (hf : AnalyticAt ℂ f (g (value ∘ v))) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f (g z)) v = op f (fun j => op (fun z => g z j) v)
namespace HolRing
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [HolRing A] [HolRing B] [HolRing C]
  {ι κ : Type} [Fintype ι] [Fintype κ]
@[simp] theorem _mtSimp_72.{_w0} : ∀ {A : Type _w0} {inst : CommRing.{_w0} A} {inst_1 : Algebra.{0, _w0} ℂ A} [self : OAI.NumberTheory.Transcendence.Analytic.HolRing.{_w0} A] {ι : Type} [inst_2 : Fintype.{0} ι] (c : ℂ) (v : ι → A), Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Analytic.HolRing.op.{_w0} (fun x => c) v) ((Algebra.algebraMap.{0, _w0} ℂ A) c) := @_root_.OAI.NumberTheory.Transcendence.Analytic.HolRing.op_const.{_w0}
@[simp] theorem _mtSimp_73.{_w0} : ∀ {A : Type _w0} {inst : CommRing.{_w0} A} {inst_1 : Algebra.{0, _w0} ℂ A} [self : OAI.NumberTheory.Transcendence.Analytic.HolRing.{_w0} A] {ι : Type} [inst_2 : Fintype.{0} ι] (i : ι) (v : ι → A), Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Analytic.HolRing.op.{_w0} (fun z => z i) v) (v i) := @_root_.OAI.NumberTheory.Transcendence.Analytic.HolRing.op_coord.{_w0}
theorem analyticAt_coord {z : ι → ℂ} (i : ι) :
    AnalyticAt ℂ (fun v => v i) z :=
  (analyticAt_pi_iff (Fm := fun (_ : ι) => ℂ) (f := fun j (v : ι → ℂ) => v j)).mp analyticAt_id i
theorem op_neg {f : (ι → ℂ) → ℂ} {v : ι → A}
    (hf : AnalyticAt ℂ f (value ∘ v)) :
    op (fun z => -f z) v = -op f v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← op_add (f := fun z => -f z) hf.neg hf]
  simp
theorem op_sub {f g : (ι → ℂ) → ℂ} {v : ι → A}
    (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z - g z) v = op f v - op g v := by
  simp only [sub_eq_add_neg]
  rw [op_add (g := fun z => -g z) hf hg.neg, op_neg hg]
theorem op_reindex (r : κ → ι) (f : (κ → ℂ) → ℂ) (v : ι → A)
    (hf : AnalyticAt ℂ f (value ∘ v ∘ r)) :
    op (fun z => f (z ∘ r)) v = op f (v ∘ r) := by
  rw [op_comp (g := fun z => z ∘ r) hf (AnalyticAt.pi fun j => analyticAt_coord (r j))]
  simp only [Function.comp_apply, op_coord]
  rfl
theorem isUnit_iff {x : A} : IsUnit x ↔ value x ≠ 0 := by
  refine ⟨fun hx => (hx.map value).ne_zero, fun h => isUnit_iff_exists_inv.mpr ?_⟩
  let v : Unit → A := fun _ => x
  refine ⟨op (fun z => (z ())⁻¹) v, ?_⟩
  have ha := analyticAt_coord (z := value ∘ v) ()
  have hb : AnalyticAt ℂ (fun z => (z ())⁻¹) (value ∘ v) := ha.inv h
  have he : (fun z => z () * (z ())⁻¹) =ᶠ[𝓝 (value ∘ v)] fun _ => (1 : ℂ) :=
    (ha.continuousAt.eventually_ne h).mono fun _ hz => mul_inv_cancel₀ hz
  simpa [op_mul ha hb] using op_congr he
theorem isLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    IsLocalRing A := by
  let := (value (A := A)).toRingHom.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [isUnit_iff, isUnit_iff]
  by_cases h : value x = 0
  · right; rw [map_sub, h, sub_zero, map_one]; exact one_ne_zero
  · exact Or.inl h
public instance : IsLocalHom (value (A := A)) where
  map_nonunit _ hu := isUnit_iff.mpr hu.ne_zero
public structure Hom (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [HolRing A] [HolRing B] extends A →ₐ[ℂ] B where
  value' (x : A) : value (toAlgHom x) = value x
  op' {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) :
    toAlgHom (op f v) = op f (fun i => toAlgHom (v i))
namespace Hom
theorem toAlgHom_injective : Function.Injective (toAlgHom (A := A) (B := B)) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl
  rfl
public instance : FunLike (Hom A B) A B where
  coe φ := φ.toAlgHom
  coe_injective := DFunLike.coe_injective.comp toAlgHom_injective
public instance : AlgHomClass (Hom A B) ℂ A B where
  map_add φ := map_add φ.toAlgHom
  map_mul φ := map_mul φ.toAlgHom
  map_one φ := map_one φ.toAlgHom
  map_zero φ := map_zero φ.toAlgHom
  commutes φ := φ.toAlgHom.commutes
theorem ext {φ ψ : Hom A B} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h
@[simp]
theorem coe_toAlgHom (φ : Hom A B) : (φ.toAlgHom : A → B) = φ := rfl
@[simp]
theorem value_apply (φ : Hom A B) (x : A) : value (φ x) = value x := φ.value' x
@[simp]
theorem map_op (φ : Hom A B) (f : (ι → ℂ) → ℂ) (v : ι → A) :
    φ (op f v) = op f (fun i => φ (v i)) := φ.op' f v
public instance (φ : Hom A B) : IsLocalHom φ where
  map_nonunit x h := isUnit_iff.mpr (by simpa using isUnit_iff.mp h)
public def id (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A A where
  toAlgHom := .id _ _
  value' _ := rfl
  op' _ _ := rfl
@[simp]
theorem id_apply (x : A) : id A x = x := rfl
public def comp (φ : Hom B C) (ψ : Hom A B) : Hom A C where
  toAlgHom := φ.toAlgHom.comp ψ.toAlgHom
  value' _ := by simp
  op' _ _ := by simp
@[simp]
theorem comp_apply (φ : Hom B C) (ψ : Hom A B) (x : A) :
    φ.comp ψ x = φ (ψ x) := rfl
public def ofAlgHom (φ : A →ₐ[ℂ] B) (hv : ∀ x, value (φ x) = value x)
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A),
      AnalyticAt ℂ f (value ∘ v) → φ (op f v) = op f (φ ∘ v)) : Hom A B where
  toAlgHom := φ
  value' := hv
  op' f v := by
    by_cases h : AnalyticAt ℂ f (value ∘ v)
    · exact ho f v h
    · rw [op_undefined h, map_zero, op_undefined]
      simpa only [Function.comp_def, hv] using h
end Hom
open scoped Classical in
public instance : HolRing ℂ where
  value := AlgHom.id ℂ ℂ
  op f v := if AnalyticAt ℂ f v then f v else 0
  op_undefined h := if_neg h
  value_op h := if_pos h
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f v
    · rw [if_pos hf, if_pos (hf.congr h)]
      exact h.eq_of_nhds
    · rw [if_neg hf, if_neg]
      exact fun hg => hf (hg.congr h.symm)
  op_const c v := if_pos analyticAt_const
  op_coord i v := if_pos (analyticAt_coord i)
  op_add hf hg := by
    simp at hf hg
    rw [if_pos hf, if_pos hg, if_pos]
    exact hf.add hg
  op_mul hf hg := by
    simp at hf hg
    rw [if_pos hf, if_pos hg, if_pos]
    exact hf.mul hg
  op_comp := by
    intro ι κ _ _ f g v hf hg
    simp at hf hg
    have hh (j : κ) : AnalyticAt ℂ (fun z => g z j) v := (analyticAt_coord j).fun_comp hg
    simp only [if_pos (hh _)]
    rw [if_pos, if_pos hf]
    exact hf.fun_comp hg
@[simp]
theorem value_complex (z : ℂ) : value z = z := rfl
theorem op_complex {f : (ι → ℂ) → ℂ} {v : ι → ℂ} (hf : AnalyticAt ℂ f v) :
    op f v = f v :=
  value_op (v := v) hf
public def residue (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A ℂ :=
  Hom.ofAlgHom value (fun _ => rfl)
    (fun _ _ hf => (value_op hf).trans (op_complex hf).symm)
@[simp]
theorem residue_apply (a : A) : residue A a = value a := rfl
end HolRing
end OAI.NumberTheory.Transcendence.Analytic
theorem _root_.OAI.NumberTheory.Transcendence.Analytic.HolRing.Hom.ext_iff.{_w0,_w1} : ∀ {A : Type _w0} {B : Type _w1} [inst : CommRing.{_w0} A] [inst_1 : CommRing.{_w1} B] [inst_2 : Algebra.{0, _w0} ℂ A] [inst_3 : Algebra.{0, _w1} ℂ B] [inst_4 : OAI.NumberTheory.Transcendence.Analytic.HolRing.{_w0} A] [inst_5 : OAI.NumberTheory.Transcendence.Analytic.HolRing.{_w1} B] {φ ψ : OAI.NumberTheory.Transcendence.Analytic.HolRing.Hom.{_w0, _w1} A B}, Eq.{max (_w0 + 1) (_w1 + 1)} φ ψ ↔ ∀ (x : A), Eq.{_w1 + 1} (φ x) (ψ x) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolRing.Hom.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Henselian ===
section
noncomputable section
open Filter Topology
open scoped Polynomial ContDiff
namespace OAI.NumberTheory.Transcendence.Analytic.HolRing
variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  {ι : Type} [Fintype ι]
theorem op_sum {J : Type*} {s : Finset J} {f : J → (ι → ℂ) → ℂ} {v : ι → A}
    (hf : ∀ j ∈ s, AnalyticAt ℂ (f j) (value ∘ v)) :
    op (fun z => ∑ j ∈ s, f j z) v = ∑ j ∈ s, op (f j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    have hs := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    simp only [Finset.sum_insert h]
    rw [op_add (hf j (Finset.mem_insert_self ..)) (Finset.analyticAt_fun_sum s hs), ih hs]
theorem op_pow {f : (ι → ℂ) → ℂ} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) (n : ℕ) :
    op (fun z => f z ^ n) v = op f v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    rw [op_mul (f := fun z => f z ^ n) (hf.pow _) hf, ih]
private theorem implicit_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E × ℂ → ℂ} {p : E} {a b : ℂ} (h : AnalyticAt ℂ f (p,a)) (hz : f (p,a) = 0)
    (hd : HasDerivAt (fun t => f (p,t)) b a) (hb : b ≠ 0) :
    ∃ g, AnalyticAt ℂ g p ∧ g p = a ∧ ∀ᶠ x in 𝓝 p, f (x,g x) = 0 := by
  have hi : (fderiv ℂ f (p,a) ∘L .inr ℂ E ℂ).IsInvertible := by
    rw [((h.differentiableAt.hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right p a)).unique hd.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 b hb), rfl⟩
  have hc := h.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨_, (hc.contDiffAt_implicitFunction pn hi).analyticAt,
    hc.implicitFunction_apply_self pn hi, (hc.eventually_apply_implicitFunction pn hi).mono
      fun _ he => he.trans hz⟩
theorem lift_root (P : A[X]) (a : ℂ)
    (ha : (P.map value.toRingHom).eval a = 0)
    (hd : (P.map value.toRingHom).derivative.eval a ≠ 0) :
    ∃ x, P.eval x = 0 ∧ value x = a := by
  let J := Fin (P.natDegree + 1)
  let v : J → A := fun i => P.coeff i
  let p := value ∘ v
  let f : (J → ℂ) × ℂ → ℂ := fun z => ∑ i : J, z.1 i * z.2 ^ (i : ℕ)
  have hf : AnalyticAt ℂ f (p,a) :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      ((analyticAt_coord i).comp analyticAt_fst).mul (analyticAt_snd.pow _)
  have hpa (t) : f (p,t) = (P.map value.toRingHom).eval t := by
    rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rfl
  obtain ⟨g,hg,hga,he⟩ := implicit_root hf ((hpa a).trans ha)
    (by simp only [hpa]; exact Polynomial.hasDerivAt ..) hd
  refine ⟨op g v, ?_, (value_op hg).trans hga⟩
  rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hz := op_congr (v := v) (f := fun z => f (z,g z)) (g := fun _ => 0) he
  dsimp only [f] at hz
  rw [op_const, map_zero,
    op_sum (f := fun i z => z i * g z ^ (i : ℕ)) (fun i _ => (analyticAt_coord i).mul (hg.pow _))] at hz
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
  rw [op_mul (g := fun z => g z ^ (i : ℕ)) (analyticAt_coord i) (hg.pow _), op_coord, op_pow hg]
theorem mem_maximalIdeal_iff [IsLocalRing A] (x : A) :
    x ∈ IsLocalRing.maximalIdeal A ↔ value x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_ne_iff]
theorem henselianLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    HenselianLocalRing A := by
  have := isLocalRing A
  constructor
  intro P _ a ha hd
  obtain ⟨x,hx,e⟩ := lift_root P (value.toRingHom a)
    (by rw [Polynomial.eval_map_apply]; exact (mem_maximalIdeal_iff _).mp ha)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact isUnit_iff.mp hd)
  exact ⟨x,hx, (mem_maximalIdeal_iff _).mpr (by rw [map_sub, sub_eq_zero]; exact e)⟩
end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.HolFamily ===
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Analytic.HolRing
variable {T : Type*} [TopologicalSpace T]
public structure Family (A : T → Type*) [∀ t, CommRing (A t)] [∀ t, Algebra ℂ (A t)]
    [∀ t, HolRing (A t)] (x : T) where
  allowed : Subalgebra ℂ (∀ t, A t)
  cont (u) (h : u ∈ allowed) : ContinuousAt (fun t => value (u t)) x
  op_mem {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (u : ι → ∀ t, A t)
      (h : ∀ i, u i ∈ allowed)
      (hf : AnalyticAt ℂ f (fun i => value (u i x))) :
    (fun t => op f (fun i => u i t)) ∈ allowed
namespace Family
variable {A : T → Type*} [∀ t, CommRing (A t)] [∀ t, Algebra ℂ (A t)]
    [∀ t, HolRing (A t)] {x : T} (F : Family A x)
public def nullIdeal : Ideal F.allowed where
  carrier := {u | ∀ᶠ t in 𝓝 x, u.1 t = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro u v hu hv
    exact (Eventually.and hu hv).mono fun _ h => add_eq_zero_iff_eq_neg.mpr
      (by rw [h.1, h.2, neg_zero])
  smul_mem' c u hu := Eventually.mono hu fun _ h => mul_eq_zero_of_right _ h
public def Stalk := F.allowed ⧸ F.nullIdeal
public instance : CommRing F.Stalk := inferInstanceAs (CommRing (_ ⧸ F.nullIdeal))
public instance : Algebra ℂ F.Stalk := inferInstanceAs (Algebra ℂ (_ ⧸ F.nullIdeal))
public def germ : F.allowed →ₐ[ℂ] F.Stalk := Ideal.Quotient.mkₐ _ _
theorem germ_surjective : Function.Surjective F.germ :=
  Ideal.Quotient.mkₐ_surjective _ _
public def repr (a : F.Stalk) : F.allowed := (F.germ_surjective a).choose
@[simp]
theorem germ_repr (a : F.Stalk) : F.germ (F.repr a) = a :=
  (F.germ_surjective a).choose_spec
theorem germ_eq_iff {u v : F.allowed} :
    F.germ u = F.germ v ↔ ∀ᶠ t in 𝓝 x, u.1 t = v.1 t := by
  refine Ideal.Quotient.eq.trans ?_
  change (∀ᶠ t in 𝓝 x, u.1 t - v.1 t = 0) ↔ _
  simp only [sub_eq_zero]
public def lift {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : F.allowed →ₐ[ℂ] B)
    (h : ∀ u : F.allowed, (∀ᶠ t in 𝓝 x, u.1 t = 0) → φ u = 0) :
    F.Stalk →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ φ h
@[simp]
theorem lift_germ {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : F.allowed →ₐ[ℂ] B) (h) (u : F.allowed) : F.lift φ h (F.germ u) = φ u :=
  rfl
public def atCenter : F.Stalk →ₐ[ℂ] A x :=
  F.lift ((Pi.evalAlgHom _ _ x).comp F.allowed.val) (fun _ h => h.self_of_nhds)
@[simp]
theorem atCenter_germ (u : F.allowed) : F.atCenter (F.germ u) = u.1 x := rfl
public def res : F.Stalk →ₐ[ℂ] ℂ := value.comp F.atCenter
@[simp]
theorem res_germ (u : F.allowed) : F.res (F.germ u) = value (u.1 x) := rfl
section Represents
public def valAt (t : T) (a : F.Stalk) : A t := (F.repr a).1 t
theorem ext_eventually {a b : F.Stalk} (h : ∀ᶠ t in 𝓝 x, F.valAt t a = F.valAt t b) :
    a = b := by simpa using F.germ_eq_iff.mpr h
theorem valAt_germ (u : F.allowed) : ∀ᶠ t in 𝓝 x, F.valAt t (F.germ u) = u.1 t :=
  F.germ_eq_iff.mp (F.germ_repr _)
theorem valAt_center (a : F.Stalk) : F.valAt x a = F.atCenter a :=
  congrArg F.atCenter (F.germ_repr a)
theorem value_valAt_center (a : F.Stalk) : value (F.valAt x a) = F.res a :=
  congrArg value (F.valAt_center a)
theorem valAt_add (a b : F.Stalk) :
    ∀ᶠ t in 𝓝 x, F.valAt t (a + b) = F.valAt t a + F.valAt t b :=
  (F.germ_eq_iff (v := F.repr a + F.repr b)).mp (by simp)
theorem valAt_mul (a b : F.Stalk) :
    ∀ᶠ t in 𝓝 x, F.valAt t (a * b) = F.valAt t a * F.valAt t b :=
  (F.germ_eq_iff (v := F.repr a * F.repr b)).mp (by simp)
theorem valAt_algebraMap (c : ℂ) :
    ∀ᶠ t in 𝓝 x, F.valAt t (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
  (F.germ_eq_iff (v := algebraMap ℂ _ c)).mp (by simp)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
omit [Fintype ι] in
theorem tendsto_value_valAt (v : ι → F.Stalk) :
    Tendsto (fun t => value ∘ (F.valAt t ∘ v)) (𝓝 x) (𝓝 (F.res ∘ v)) := by
  rw [tendsto_pi_nhds]
  intro i
  dsimp only [Function.comp_apply]
  rw [← F.value_valAt_center]
  exact F.cont _ (F.repr (v i)).2
theorem eventually_analyticAt {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    ∀ᶠ t in 𝓝 x, AnalyticAt ℂ f (value ∘ (F.valAt t ∘ v)) :=
  (F.tendsto_value_valAt v).eventually hf.eventually_analyticAt
open scoped Classical in
public def germOp (f : (ι → ℂ) → ℂ) (v : ι → F.Stalk) : F.Stalk :=
  if hf : AnalyticAt ℂ f (F.res ∘ v) then
    F.germ ⟨(fun t => op f (F.valAt t ∘ v)), F.op_mem f
      (fun i t => F.valAt t (v i)) (fun i => (F.repr (v i)).2)
      (by simp only [value_valAt_center]; exact hf)⟩
  else 0
theorem valAt_germOp {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    ∀ᶠ t in 𝓝 x, F.valAt t (F.germOp f v) = op f (F.valAt t ∘ v) := by
  rw [germOp, dif_pos hf]
  exact F.valAt_germ _
theorem res_germOp {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    F.res (F.germOp f v) = f (F.res ∘ v) := by
  rw [← F.value_valAt_center, (F.valAt_germOp hf).self_of_nhds,
    value_op (F.eventually_analyticAt hf).self_of_nhds]
  exact congrArg f (funext fun i => F.value_valAt_center (v i))
end Represents
public instance : HolRing F.Stalk where
  value := F.res
  op := F.germOp
  op_undefined h := dif_neg h
  value_op := F.res_germOp
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f (F.res ∘ v)
    · apply F.ext_eventually
      filter_upwards [F.valAt_germOp hf, F.valAt_germOp (hf.congr h),
        (F.tendsto_value_valAt v).eventually (eventually_eventually_nhds.mpr h)] with _ e e' H
      rw [e, e']
      exact op_congr H
    · have hg : ¬AnalyticAt ℂ g (F.res ∘ v) := fun hg => hf (hg.congr h.symm)
      simp only [germOp, dif_neg hf, dif_neg hg]
  op_const c v := by
    apply F.ext_eventually
    filter_upwards [F.valAt_algebraMap c,
      F.valAt_germOp (f := fun _ => c) (v := v) analyticAt_const] with _ h e
    rw [e, h, op_const]
  op_coord i v := by
    apply F.ext_eventually
    filter_upwards [F.valAt_germOp (v := v) (analyticAt_coord i)] with _ e
    rw [e, op_coord]; rfl
  op_add := by
    intro ι _ f g v hf hg
    apply F.ext_eventually
    have ha : AnalyticAt ℂ (fun z => f z + g z) (F.res ∘ v) := hf.add hg
    filter_upwards [F.valAt_germOp ha, F.valAt_add (F.germOp f v) (F.germOp g v),
      F.valAt_germOp hf, F.valAt_germOp hg, F.eventually_analyticAt hf,
      F.eventually_analyticAt hg] with _ a b c d f' g'
    rw [a, b, c, d, op_add f' g']
  op_mul := by
    intro ι _ f g v hf hg
    apply F.ext_eventually
    have ha : AnalyticAt ℂ (fun z => f z * g z) (F.res ∘ v) := hf.mul hg
    filter_upwards [F.valAt_germOp ha, F.valAt_mul (F.germOp f v) (F.germOp g v),
      F.valAt_germOp hf, F.valAt_germOp hg, F.eventually_analyticAt hf,
      F.eventually_analyticAt hg] with _ a b c d f' g'
    rw [a, b, c, d, op_mul f' g']
  op_comp := by
    intro ι κ _ _ f g v hf hg
    apply F.ext_eventually
    let b : κ → F.Stalk := fun j => F.germOp (fun z => g z j) v
    change ∀ᶠ t in 𝓝 x, _ = F.valAt t (F.germOp f b)
    have hj (j : κ) : AnalyticAt ℂ (fun z => g z j) (F.res ∘ v) :=
      (analyticAt_coord j).fun_comp hg
    have hb : AnalyticAt ℂ f (F.res ∘ b) := by
      rw [show F.res ∘ b = g (F.res ∘ v) from funext fun j => F.res_germOp (hj j)]
      exact hf
    filter_upwards [F.valAt_germOp (hf.fun_comp hg), F.valAt_germOp hb,
      eventually_all.mpr (fun j => F.valAt_germOp (hj j)),
      (F.tendsto_value_valAt v).eventually hg.eventually_analyticAt,
      (hg.continuousAt.tendsto.comp (F.tendsto_value_valAt v)).eventually
        hf.eventually_analyticAt] with t e e' h hg' hf'
    rw [e, e', show F.valAt t ∘ b =
      (fun j => op (fun z => g z j) (F.valAt t ∘ v)) from funext h]
    exact op_comp hf' hg'
theorem value_eq (a : F.Stalk) : value a = F.res a := rfl
@[simp]
theorem value_germ (u : F.allowed) : value (F.germ u) = value (u.1 x) := rfl
variable {ι : Type} [Fintype ι]
theorem valAt_op {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (value ∘ v)) :
    ∀ᶠ t in 𝓝 x, F.valAt t (op f v) = op f (F.valAt t ∘ v) :=
  F.valAt_germOp hf
theorem op_germ (f : (ι → ℂ) → ℂ) (u : ι → F.allowed)
    (hf : AnalyticAt ℂ f (fun i => value ((u i).1 x))) :
    op f (fun i => F.germ (u i)) =
      F.germ ⟨fun t => op f (fun i => (u i).1 t),
        F.op_mem f _ (fun i => (u i).2) hf⟩ := by
  let b : F.allowed := ⟨_, F.op_mem f _ (fun i => (u i).2) hf⟩
  change _ = F.germ b
  apply F.ext_eventually
  filter_upwards [F.valAt_op (v := fun i => F.germ (u i)) hf, F.valAt_germ b,
    eventually_all.mpr (fun i => F.valAt_germ (u i))] with _ e e' h
  rw [e, e']
  exact congrArg (op f) (funext h)
public def liftHom {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    (φ : F.allowed →ₐ[ℂ] B)
    (h : ∀ u : F.allowed, (∀ᶠ t in 𝓝 x, u.1 t = 0) → φ u = 0)
    (hv : ∀ u, value (φ u) = value (u.1 x))
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (u : ι → F.allowed)
      (hf : AnalyticAt ℂ f (fun i => value ((u i).1 x))),
      φ ⟨fun t => op f (fun i => (u i).1 t),
        F.op_mem f _ (fun i => (u i).2) hf⟩ = op f (φ ∘ u)) : Hom F.Stalk B :=
  .ofAlgHom (F.lift φ h)
    (by intro a; obtain ⟨u, rfl⟩ := F.germ_surjective a; exact hv u)
    (by
      intro _ _ f v hf
      let u := F.repr ∘ v
      have he : (fun i => F.germ (u i)) = v := funext fun _ => F.germ_repr _
      rw [← he] at hf ⊢
      rw [F.op_germ f u hf]
      exact ho f u hf)
@[simp]
theorem liftHom_germ {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    (φ : F.allowed →ₐ[ℂ] B) (h hv ho) (u : F.allowed) :
    F.liftHom φ h hv ho (F.germ u) = φ u := rfl
end Family
end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.HolOs ===
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Analytic
open HolRing
variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
public def holFamily (x : X) : HolRing.Family (fun _ => ℂ) x where
  allowed :=
    { carrier := {f | HolAt f x}
      mul_mem' := fun h g => OAI.NumberTheory.Transcendence.Analytic.RegAt.mul h g
      add_mem' := fun h g => OAI.NumberTheory.Transcendence.Analytic.RegAt.add h g
      algebraMap_mem' := fun _ => regAt_const }
  cont _ h := OAI.NumberTheory.Transcendence.Analytic.RegAt.continuousAt h
  op_mem f u h hf := by
    have hu : HolAt (fun y i => u i y) x := regAt_pi.mpr h
    change AnalyticAt ℂ f (fun i => u i x) at hf
    apply ((holAt_of_analyticAt hf).comp hu).congr
    filter_upwards [hu.continuousAt.tendsto.eventually hf.eventually_analyticAt] with _ hy
    exact (op_complex hy).symm
public def HolOs (x : X) := (holFamily x).Stalk
variable {x : X}
public instance : CommRing (HolOs x) := inferInstanceAs (CommRing (holFamily x).Stalk)
public instance : Algebra ℂ (HolOs x) := inferInstanceAs (Algebra ℂ (holFamily x).Stalk)
public instance : HolRing (HolOs x) := inferInstanceAs (HolRing (holFamily x).Stalk)
public instance : IsLocalRing (HolOs x) := HolRing.isLocalRing _
open scoped Classical in
public def holGerm (x : X) (f : X → ℂ) : HolOs x :=
  if h : HolAt f x then (holFamily x).germ ⟨f, h⟩ else 0
variable {f g : X → ℂ}
theorem holGerm_of_holAt (h : HolAt f x) :
    holGerm x f = (holFamily x).germ ⟨f, h⟩ := dif_pos h
public def HolOs.rep (a : HolOs x) : X → ℂ := ((holFamily x).repr a).1
theorem HolOs.holAt_rep (a : HolOs x) : HolAt a.rep x := ((holFamily x).repr a).2
@[simp]
theorem HolOs.holGerm_rep (a : HolOs x) : holGerm x a.rep = a := by
  rw [holGerm_of_holAt a.holAt_rep]
  exact (holFamily x).germ_repr a
theorem holGerm_eq_iff (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x f = holGerm x g ↔ f =ᶠ[𝓝 x] g := by
  rw [holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact (holFamily x).germ_eq_iff
theorem holGerm_congr (h : f =ᶠ[𝓝 x] g) : holGerm x f = holGerm x g := by
  by_cases hf : HolAt f x
  · exact (holGerm_eq_iff hf (hf.congr h)).mpr h
  · have hg : ¬ HolAt g x := fun hg => hf (hg.congr h.symm)
    simp [holGerm, hf, hg]
theorem HolOs.ext_rep {a b : HolOs x} (h : a.rep =ᶠ[𝓝 x] b.rep) : a = b := by
  simpa using holGerm_congr h
theorem value_holGerm (hf : HolAt f x) : value (holGerm x f) = f x := by
  rw [holGerm_of_holAt hf]
  rfl
@[simp]
theorem HolOs.rep_self (a : HolOs x) : a.rep x = value a := by
  simpa using (value_holGerm a.holAt_rep).symm
theorem rep_holGerm (hf : HolAt f x) : (holGerm x f).rep =ᶠ[𝓝 x] f :=
  (holGerm_eq_iff (HolOs.holAt_rep _) hf).mp (HolOs.holGerm_rep _)
@[simp]
theorem holGerm_const (c : ℂ) : holGerm x (fun _ => c) = algebraMap ℂ _ c := by
  rw [holGerm_of_holAt regAt_const]
  exact (holFamily x).germ.commutes c
theorem holGerm_add (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y + g y) = holGerm x f + holGerm x g := by
  have h : HolAt (fun y => f y + g y) x := hf.add hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_add (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩
theorem holGerm_sub (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y - g y) = holGerm x f - holGerm x g := by
  have h : HolAt (fun y => f y - g y) x := hf.sub hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_sub (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩
theorem holGerm_mul (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y * g y) = holGerm x f * holGerm x g := by
  have h : HolAt (fun y => f y * g y) x := hf.mul hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_mul (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩
theorem holGerm_neg (hf : HolAt f x) :
    holGerm x (fun y => -f y) = -holGerm x f := by
  have h : HolAt (fun y => -f y) x := hf.neg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf]
  exact map_neg (holFamily x).germ ⟨f, hf⟩
variable {ι : Type} [Fintype ι]
theorem op_holGerm {u : ι → X → ℂ} (hu : ∀ i, HolAt (u i) x)
    (p : (ι → ℂ) → ℂ) (hp : AnalyticAt ℂ p (fun i => u i x)) :
    op p (fun i => holGerm x (u i)) =
      holGerm x (fun y => p (fun i => u i y)) := by
  have hu' : HolAt (fun y i => u i y) x := regAt_pi.mpr hu
  have h : HolAt (fun y => p (fun i => u i y)) x :=
    (holAt_of_analyticAt hp).comp hu'
  simp_rw [holGerm_of_holAt h, holGerm_of_holAt (hu _)]
  refine ((holFamily x).op_germ p (fun i => ⟨u i, hu i⟩) hp).trans ?_
  apply (holFamily x).germ_eq_iff.mpr
  filter_upwards [hu'.continuousAt.tendsto.eventually hp.eventually_analyticAt] with _ hy
  exact op_complex hy
namespace HolOs
theorem rep_op (v : ι → HolOs x) (p : (ι → ℂ) → ℂ)
    (hp : AnalyticAt ℂ p (value ∘ v)) :
    (op p v).rep =ᶠ[𝓝 x] fun y => p (fun i => (v i).rep y) := by
  have h : AnalyticAt ℂ p (fun i => (v i).rep x) := by
    simp only [rep_self]
    exact hp
  have h₁ (i : ι) := (v i).holAt_rep
  apply (holGerm_eq_iff (HolOs.holAt_rep _)
    ((holAt_of_analyticAt h).comp (regAt_pi.mpr h₁))).mp
  simpa [Function.comp_def] using op_holGerm h₁ p h
public def preAux {s : X → Y} (hs : HolAt s x) :
    (holFamily (s x)).allowed →ₐ[ℂ] (holFamily x).allowed where
  toFun g := ⟨g.1 ∘ s, (show HolAt g.1 (s x) from g.2).comp hs⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl
public def pull (s : X → Y) (hs : HolAt s x) : Hom (HolOs (s x)) (HolOs x) :=
  (holFamily _).liftHom ((holFamily x).germ.comp (preAux hs))
    (fun _ hu => Eq.trans
      (((holFamily x).germ_eq_iff (v := 0)).mpr (hs.continuousAt.tendsto.eventually hu))
      (map_zero (holFamily x).germ))
    (fun _ => rfl)
    (fun p u hp => ((holFamily x).op_germ p (preAux hs ∘ u) hp).symm)
theorem pull_holGerm (s : X → Y) (hs : HolAt s x)
    {p : Y → ℂ} (hp : HolAt p (s x)) :
    pull s hs (holGerm (s x) p) = holGerm x (p ∘ s) := by
  rw [holGerm_of_holAt hp, holGerm_of_holAt (hp.comp hs)]
  rfl
theorem rep_pull (s : X → Y) (hs : HolAt s x) (a : HolOs (s x)) :
    (pull s hs a).rep =ᶠ[𝓝 x] a.rep ∘ s := by
  apply (holGerm_eq_iff (holAt_rep _) (a.holAt_rep.comp hs)).mp
  rw [← pull_holGerm s hs a.holAt_rep, holGerm_rep, holGerm_rep]
@[simp]
theorem pull_id (a : HolOs x) : pull id regAt_id a = a :=
  ext_rep (rep_pull id regAt_id a)
theorem pull_comp (s : X → Y) (hs : HolAt s x)
    (t : Y → Z) (ht : HolAt t (s x)) (a : HolOs (t (s x))) :
    pull (fun x => t (s x)) (ht.comp hs) a = pull s hs (pull t ht a) := by
  rw [← holGerm_rep a, pull_holGerm (fun x => t (s x)) _ a.holAt_rep,
    pull_holGerm _ _ a.holAt_rep,
    pull_holGerm _ _ (a.holAt_rep.comp ht)]
  rfl
public def pull' (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y) :
    Hom (HolOs y) (HolOs x) :=
  e ▸ pull s hs
theorem pull'_holGerm (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y)
    {p : Y → ℂ} (hp : HolAt p y) :
    pull' s hs e (holGerm y p) = holGerm x (p ∘ s) := by
  subst y
  exact pull_holGerm _ _ hp
theorem rep_pull' (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y)
    (a : HolOs y) :
    (pull' s hs e a).rep =ᶠ[𝓝 x] a.rep ∘ s := by
  subst y
  exact rep_pull _ _ _
theorem pull'_congr {s t : X → Y} (h : s =ᶠ[𝓝 x] t)
    (hs : HolAt s x) (ht : HolAt t x)
    {y : Y} (es : s x = y) (et : t x = y) :
    pull' s hs es = pull' t ht et := by
  apply HolRing.Hom.ext; intro a
  exact ext_rep ((rep_pull' _ _ _ a).trans ((h.fun_comp a.rep).trans
    (rep_pull' _ _ _ a).symm))
end HolOs
namespace HolOs
variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  {c : ι → ℂ}
public def coord (c : ι → ℂ) (i : ι) : HolOs c :=
  holGerm c (fun z => z i)
omit [Fintype ι] in
@[simp]
theorem value_coord (i : ι) : value (coord c i) = c i :=
  value_holGerm (regAt_apply _)
theorem op_coord (f : (ι → ℂ) → ℂ) (hf : AnalyticAt ℂ f c) :
    op f (coord c) = holGerm c f :=
  op_holGerm (fun _ => regAt_apply _) _ hf
theorem op_coord_rep (a : HolOs c) : op a.rep (coord c) = a :=
  (op_coord _ a.holAt_rep.analyticAt).trans a.holGerm_rep
theorem hom_coord_ext {φ ψ : Hom (HolOs c) A}
    (h : ∀ i, φ (coord c i) = ψ (coord c i)) : φ = ψ := by
  apply HolRing.Hom.ext; intro a
  rw [← op_coord_rep a, Hom.map_op, Hom.map_op]
  exact congrArg (op _) (funext h)
variable (v : ι → A) (h : value ∘ v = c)
include h in
theorem op_rep_holGerm {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f c) :
    op (holGerm c f).rep v = op f v := by
  apply op_congr
  rw [h]
  exact rep_holGerm (holAt_iff.mpr hf)
public def evalAux : (holFamily c).allowed →ₐ[ℂ] A := by
  have hf (a : (holFamily c).allowed) : AnalyticAt ℂ a.1 (value ∘ v) := by
    rw [h]
    exact holAt_iff.mp a.2
  exact
    { toFun := fun a => op a.1 v
      map_one' := (op_const 1 v).trans (map_one _)
      map_zero' := (op_const 0 v).trans (map_zero _)
      map_mul' := fun a b => op_mul (hf a) (hf b)
      map_add' := fun a b => op_add (hf a) (hf b)
      commutes' := fun _ => op_const _ _ }
public def eval : Hom (HolOs c) A :=
  (holFamily c).liftHom (evalAux v h)
    (by
      intro a e
      change op a.1 v = 0
      refine (op_congr (g := fun _ => 0) (by rw [h]; exact e)).trans ?_
      rw [op_const, map_zero])
    (by
      intro a
      change value (op a.1 v) = a.1 c
      rw [value_op, h]
      rw [h]
      exact holAt_iff.mp a.2)
    (by
      intro κ _ f u hf
      let g : (ι → ℂ) → κ → ℂ := fun t i => (u i).1 t
      have hg : AnalyticAt ℂ g (value ∘ v) := by
        rw [h]
        exact AnalyticAt.pi fun i => holAt_iff.mp (u i).2
      have hf' : AnalyticAt ℂ f (g (value ∘ v)) := by rw [h]; exact hf
      refine Eq.trans (op_congr ?_) (op_comp hf' hg)
      filter_upwards [hg.continuousAt.tendsto.eventually hf'.eventually_analyticAt] with _ ht
      exact op_complex ht)
theorem eval_holGerm {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f c) :
    eval v h (holGerm c f) = op f v := by
  rw [holGerm_of_holAt (holAt_iff.mpr hf)]
  rfl
@[simp]
theorem eval_coord (i : ι) :
    eval v h (coord c i) = v i :=
  (eval_holGerm v h (analyticAt_coord i)).trans (HolRing.op_coord _ _)
end HolOs
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Polynomial ===
section
section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Transcendence.Analytic
variable {k : Reg} {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
  {R σ : Type*} [CommRing R]
namespace OAI.NumberTheory.Transcendence.Analytic.RegAt
theorem mvEval (P : MvPolynomial σ ℂ) {v : T → σ → ℂ} (hv : OAI.NumberTheory.Transcendence.Analytic.RegAt k v t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => P.eval (v x)) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact regAt_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hv.apply i)
theorem mvEval₂Hom (P : MvPolynomial σ R)
    {f : T → R →+* ℂ} (hf : ∀ r, OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => f x r) t)
    {v : T → σ → ℂ} (hv : ∀ i, OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => v x i) t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => MvPolynomial.eval₂Hom (f x) (v x) P) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval₂Hom_C]; exact hf _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hP.mul (hv i)
end OAI.NumberTheory.Transcendence.Analytic.RegAt
open AlgebraicGeometry
theorem regAt_pt_mvEval₂Hom {R σ : Type} [CommRing R]
    {f : T → R →+* ℂ} {v : T → σ → ℂ}
    (hf : OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => (f x : R → ℂ)) t) (hv : OAI.NumberTheory.Transcendence.Analytic.RegAt k v t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t := by
  rw [Sp.regAt_pt_iff, regAt_pi']
  filter_upwards [hf.eventually, hv.eventually] with _ hf hv P
  exact OAI.NumberTheory.Transcendence.Analytic.RegAt.mvEval₂Hom P (fun r => hf.apply r) (fun i => hv.apply i)
theorem OAI.NumberTheory.Transcendence.Analytic.RegAt.pt_mvEval {σ : Type} {v : T → σ → ℂ} (hv : OAI.NumberTheory.Transcendence.Analytic.RegAt k v t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => Sp.pt (MvPolynomial.eval (v x))) t :=
  regAt_pt_mvEval₂Hom regAt_const hv
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Etale ===
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory
namespace AlgebraicGeometry
namespace Sp
variable {R S : Type} [CommRing R] [CommRing S]
  {T : Type} [TopologicalSpace T] [Plots T] {t : T}
private def holGermHom {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t) :
    R →+* HolOs t where
  toFun a := holGerm t fun z => u z a
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; exact holGerm_add (hu.apply a) (hu.apply b)
  map_mul' a b := by simp only [map_mul]; exact holGerm_mul (hu.apply a) (hu.apply b)
private theorem factor {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    (f : R →+* S) (hf : Function.Surjective f) (hfg : (RingHom.ker f).FG)
    (v : S →+* HolOs t) (he : holGermHom hu = v.comp f) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = HolRing.value.toRingHom.comp v ∧
      ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  obtain ⟨s,hs⟩ := hfg
  have hz : ∀ᶠ z in 𝓝 t, ∀ r ∈ s, u z r = 0 := by
    refine (eventually_all_finset _).mpr fun r hr => ?_
    have hr0 : f r = 0 := RingHom.mem_ker.mp (hs.le <| Submodule.subset_span hr)
    apply (holGerm_eq_iff (hu.apply r) regAt_const).mp
    change holGermHom hu r = _
    rw [he, RingHom.comp_apply, hr0, holGerm_const, map_zero, map_zero]
  classical
  let w := fun z => if h : RingHom.ker f ≤ RingHom.ker (u z) then
      f.liftOfSurjective hf ⟨u z,h⟩ else HolRing.value.toRingHom.comp v
  have hw : ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
    filter_upwards [hz] with z hz'
    have h : RingHom.ker f ≤ RingHom.ker (u z) := by rw [← hs]; exact Ideal.span_le.mpr hz'
    simp only [w, dif_pos h, RingHom.liftOfSurjective_comp]
  refine ⟨w, ?_, ?_, hw⟩
  · unfold HolAt; rw [regAt_pi']
    filter_upwards [eventually_eventually_nhds.mpr hw, hu.eventually] with z h hz b
    obtain ⟨r,rfl⟩ := hf b
    exact (hz.apply r).congr (h.mono fun _ e => DFunLike.congr_fun e.symm r)
  · apply (RingHom.cancel_right hf).mp
    rw [hw.self_of_nhds, RingHom.comp_assoc, ← he]
    exact RingHom.ext fun r => (value_holGerm (hu.apply r)).symm
open MvPolynomial in
private theorem exists_lift {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    {f : R →+* S} (hf : f.Smooth) {x : S →+* ℂ} (hx : x.comp f = u t) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = x ∧ ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  have := HolRing.henselianLocalRing (HolOs t)
  have surj : Function.Surjective (HolRing.value (A := HolOs t)).toRingHom :=
    fun c => ⟨algebraMap ℂ _ c, HolRing.value.commutes c⟩
  have : IsLocalHom (HolRing.value (A := HolOs t)).toRingHom :=
    ⟨fun _ hx => HolRing.isUnit_iff.mpr hx.ne_zero⟩
  obtain ⟨v,rfl,hv⟩ := hf.exists_lift_henselian surj (y := holGermHom hu)
    (hx.trans (RingHom.ext fun r => (value_holGerm (hu.apply r)).symm))
  let := f.toAlgebra
  have : Algebra.Smooth R S := hf
  obtain ⟨n,P,hP,hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let y := fun z => eval₂Hom (u z) (fun i => (v (P (X i))).rep z)
  have hy : HolAt (fun z => (y z : _ → ℂ)) t := Sp.regAt_pt_iff.mp
    (regAt_pt_mvEval₂Hom hu (OAI.NumberTheory.Transcendence.Analytic.RegAt.pi fun _ => HolOs.holAt_rep _))
  have yc (z) : (y z).comp C = u z := eval₂Hom_comp_C ..
  have Pc : P.toRingHom.comp C = f := P.comp_algebraMap
  have he : holGermHom hy = v.comp P.toRingHom := by
    refine ringHom_ext' ?_ fun i => ?_
    · rw [RingHom.comp_assoc, Pc, hv]
      exact RingHom.ext fun r => holGerm_congr (.of_forall fun z => DFunLike.congr_fun (yc z) r)
    · change holGerm t (fun z => y z (X i)) = v (P (X i))
      simp [y]
  obtain ⟨w,hw,hw0,e⟩ := factor hy P.toRingHom hP hfg v he
  exact ⟨w,hw,hw0, e.mono fun z h => by rw [← Pc, ← RingHom.comp_assoc, h, yc]⟩
private theorem lift_pt {f : R →+* S} (hf : f.Smooth)
    {u : T → (Sp R).pt ℂ} (hu : HolAt u t)
    {x : (Sp S).pt ℂ} (hx : (Sp.map f).pt x = u t) :
    ∃ w, HolAt w t ∧ w t = x ∧ (Sp.map f).pt ∘ w =ᶠ[𝓝 t] u := by
  have h : x.toRingHom.comp f = (u t).toRingHom := by rw [← hx, Sp.map_pt, Sp.toRingHom_pt]
  obtain ⟨w,hw,hw0,e⟩ := exists_lift (Sp.regAt_point_iff.mp hu) hf h
  refine ⟨fun z => Sp.pt (w z), Sp.regAt_pt_iff.mpr hw,
    by simp only [hw0,Sp.pt_toRingHom], e.mono fun z he => ?_⟩
  rw [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt, he, Sp.pt_toRingHom]
end Sp
namespace Scheme.Hom
variable {X Y : Scheme.{0}} {f : X ⟶ Y}
section
variable {x : X.pt ℂ}
theorem holIsoAt_pt_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (x : X.pt ℂ) :
    HolIsoAt f.pt x :=
  letI := Nonempty.intro x
  f.ptOpenChart.holIsoAt (by simp)
theorem SmoothAt.exists_ptSection (h : f.SmoothAt x.support) :
    ∃ g : Y.pt ℂ → X.pt ℂ, HolAt g (f.pt x) ∧ g (f.pt x) = x ∧
      f.pt ∘ g =ᶠ[𝓝 (f.pt x)] id := by
  obtain ⟨R,S,_,_,i,_,j,_,p,hx,e,hp⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp]
  obtain ⟨u,hu,l,r⟩ := (i.holIsoAt_pt_of_isOpenImmersion ((Sp.map p).pt x)).exists_inverse
  obtain ⟨w,hw,hw0,hew⟩ := Sp.lift_pt hp hu l.self_of_nhds.symm
  refine ⟨j.pt ∘ w, (j.regAt_pt _).comp hw, congrArg j.pt hw0, ?_⟩
  refine EventuallyEq.trans ?_ r
  filter_upwards [hew] with z he
  rw [Function.comp_apply, Function.comp_apply, ← pt.pt_comp, ← e, pt.pt_comp,
    Function.comp_apply, ← he]
  rfl
theorem SmoothAt.map_nhds_pt (h : f.SmoothAt x.support) :
    map f.pt (𝓝 x) = 𝓝 (f.pt x) := by
  obtain ⟨g,hg,l,r⟩ := h.exists_ptSection
  refine le_antisymm f.continuous_pt.continuousAt ?_
  have h' : Tendsto g (𝓝 (f.pt x)) (𝓝 x) := hg.continuousAt.tendsto.trans_eq (congrArg _root_.nhds l)
  simpa only [map_map, map_congr r, map_id] using map_mono (m := f.pt) h'
theorem isOpenMap_pt (f : X ⟶ Y) [Smooth f] :
    IsOpenMap (f.pt : X.pt ℂ → _) :=
  IsOpenMap.of_nhds_le fun _ => (f.smoothAt _).map_nhds_pt.ge
theorem holIsoAt_pt (f : X ⟶ Y) [Etale f] (x : X.pt ℂ) :
    HolIsoAt f.pt x := by
  obtain ⟨g,hg,l,r⟩ := (f.smoothAt x.support).exists_ptSection
  refine ⟨f.regAt_pt _,g,hg,?_,r⟩
  obtain ⟨U,hU,hx,hi⟩ := f.isLocallyInjective_pt x
  have hc := f.continuous_pt.continuousAt (x := x)
  have ht : Tendsto (g ∘ f.pt) (𝓝 x) (𝓝 x) :=
    (hg.continuousAt.comp hc).tendsto.trans_eq (congrArg nhds l)
  filter_upwards [hc.tendsto.eventually r, hU.eventually_mem hx,
    ht.eventually (hU.eventually_mem hx)] with z e hz hz'
  exact hi hz' hz e
theorem EtaleAt.holIsoAt_pt (h : f.EtaleAt x.support) : HolIsoAt f.pt x := by
  obtain ⟨U,hx,he⟩ := h.nhds
  obtain ⟨x,rfl⟩ : ∃ z, U.ι.pt z = x :=
    ⟨_, x.pt_lift U.ι (by rwa [U.range_ι])⟩
  exact (U.ι.holIsoAt_pt_of_isOpenImmersion x).comp_iff.mp
    (((U.ι ≫ f).holIsoAt_pt x).congr (.of_forall fun _ => pt.pt_comp ..))
theorem isLocalHomeomorph_pt (f : X ⟶ Y) [Etale f] :
    IsLocalHomeomorph (f.pt : X.pt ℂ → _) :=
  HolIsoAt.isLocalHomeomorph f.holIsoAt_pt
end
variable {S : Scheme.{0}} {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
  {x : π.An s}
private theorem anSectionAux {g : Y.pt ℂ → X.pt ℂ}
    (w : f ≫ π' = π)
    (hg : HolAt g (f.pt x.1)) (l : g (f.pt x.1) = x.1)
    (r : f.pt ∘ g =ᶠ[𝓝 (f.pt x.1)] id) :
    ∃ h, HolAt h (f.an w x) ∧ h (f.an w x) = x ∧
      f.an w ∘ h =ᶠ[𝓝 (f.an w x)] id ∧
      ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
  classical
  let h := fun y : π'.An s => if hy : π.pt (g y.1) = s then (⟨_,hy⟩ : π.An s) else x
  have er : ∀ᶠ y in 𝓝 (f.an w x), f.pt (g y.1) = y.1 :=
    (continuous_subtype_val.continuousAt (x := f.an w x)).tendsto.eventually r
  have eh : ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
    filter_upwards [er] with y he
    have hy : π.pt (g y.1) = s := by rw [← w, pt.pt_comp, he]; exact y.2
    simp [h,hy]
  refine ⟨h,regAt_subtype.mpr ((hg.comp (f := Subtype.val) (x := f.an w x) regAt_subtype_val).congr
      (eh.mono fun _ e => e.symm)),
    Subtype.ext (eh.self_of_nhds.trans l), ?_,eh⟩
  filter_upwards [er,eh] with y er e
  exact Subtype.ext ((congrArg f.pt e).trans er)
theorem SmoothAt.exists_anSection (h : f.SmoothAt x.1.support)
    (w : f ≫ π' = π) :
    ∃ g, HolAt g (f.an w x) ∧ g (f.an w x) = x ∧
      f.an w ∘ g =ᶠ[𝓝 (f.an w x)] id :=
  let ⟨_,hg,l,r⟩ := h.exists_ptSection
  let ⟨_,a,b,c,_⟩ := anSectionAux (x := x) w hg l r
  ⟨_,a,b,c⟩
theorem SmoothAt.map_nhds_an (h : f.SmoothAt x.1.support)
    (w : f ≫ π' = π) :
    map (f.an w) (𝓝 x) = 𝓝 (f.an w x) := by
  obtain ⟨g,hg,l,r⟩ := h.exists_anSection w
  refine le_antisymm (f.continuous_an w).continuousAt ?_
  have h' : Tendsto g (𝓝 (f.an w x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg _root_.nhds l)
  simpa only [map_map, map_congr r, map_id] using map_mono (m := f.an w) h'
variable (f) in
theorem isOpenMap_an [Smooth f] (w : f ≫ π' = π) :
    IsOpenMap (f.an (s := s) w) :=
  IsOpenMap.of_nhds_le fun _ => ((f.smoothAt _).map_nhds_an w).ge
theorem EtaleAt.holIsoAt_an (h : f.EtaleAt x.1.support)
    (w : f ≫ π' = π) : HolIsoAt (f.an w) x := by
  obtain ⟨g,hg,l,r⟩ := h.holIsoAt_pt.exists_inverse
  obtain ⟨a,ha,_,r',e⟩ := anSectionAux (x := x) w hg l.self_of_nhds r
  refine ⟨f.regAt_an w _,a,ha,?_,r'⟩
  filter_upwards [(f.continuous_an w).continuousAt.tendsto.eventually e,
    continuous_subtype_val.continuousAt.tendsto.eventually l] with _ he hl
  exact Subtype.ext (he.trans hl)
variable (f)
theorem holIsoAt_an [Etale f] (w : f ≫ π' = π) (x : π.An s) :
    HolIsoAt (f.an w) x :=
  (f.etaleAt _).holIsoAt_an w
theorem isLocalHomeomorph_an [Etale f] (w : f ≫ π' = π) :
    IsLocalHomeomorph (f.an (s := s) w) :=
  HolIsoAt.isLocalHomeomorph (f.holIsoAt_an w)
end Scheme.Hom
end AlgebraicGeometry
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.SolEquiv ===
section
section
noncomputable section
open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
universe u
variable {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R A] [Algebra R B] {ι : R →+* C}
public def pt (x : Sol ι A) : (Sp A).pt C := Sp.pt x.toRingHom
@[simp]
theorem toRingHom_pt (x : Sol ι A) : x.pt.toRingHom = x.toRingHom :=
  Sp.toRingHom_pt _
theorem pt_over (x : Sol ι A) : (Sp.map (algebraMap R A)).pt x.pt = Sp.pt ι := by
  have h : x.toRingHom.comp (algebraMap R A) = ι := RingHom.ext x.commutes
  rw [Sp.map_pt, toRingHom_pt, h]
@[simp]
theorem pt_map (x : Sol ι A) (σ : C →+* D) :
    (x.map σ).pt = x.pt.map σ :=
  (Sp.pt_map x.toRingHom σ).symm
theorem pt_comp (x : Sol ι B) (f : A →ₐ[R] B) :
    (x.comp f).pt = (Sp.map f.toRingHom).pt x.pt := by
  rw [Sp.map_pt, toRingHom_pt]
  rfl
theorem pt_injective : Function.Injective (pt : Sol ι A → _) := by
  intro x y h
  have he : x.toRingHom = y.toRingHom := by rw [← toRingHom_pt, h, toRingHom_pt]
  exact Sol.ext fun a => DFunLike.congr_fun he a
public def ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    Sol ι A where
  toRingHom := x.toRingHom
  commutes' := by
    have he := congrArg Scheme.pt.toRingHom h
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at he
    exact fun r => DFunLike.congr_fun he r
@[simp]
theorem ofPt_apply (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) (a : A) :
    ofPt x h a = x.toRingHom a := rfl
@[simp]
theorem pt_ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    (ofPt x h).pt = x := Sp.pt_toRingHom x
@[simp]
theorem ofPt_pt (x : Sol ι A) : ofPt x.pt x.pt_over = x :=
  pt_injective (pt_ofPt _ _)
public def ptEquiv (ι : R →+* C) (A : Type u) [CommRing A] [Algebra R A] :
    Sol ι A ≃ {x : (Sp A).pt C // (Sp.map (algebraMap R A)).pt x = Sp.pt ι} where
  toFun x := ⟨x.pt, x.pt_over⟩
  invFun x := ofPt x.1 x.2
  left_inv := ofPt_pt
  right_inv _ := Subtype.ext (pt_ofPt _ _)
end OAI.NumberTheory.Transcendence.Sol
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : R →+* ℂ} {k : Reg}
theorem regAt_pt (x : Sol ι A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k pt x :=
  Sp.regAt_pt_iff.mpr (regAt_coe_iff.mpr regAt_id)
theorem regAt_ptEquiv (x : Sol ι A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (ptEquiv ι A) x :=
  regAt_subtype.mpr (regAt_pt _)
theorem regAt_ptEquiv_symm
    (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (ptEquiv ι A).symm x :=
  regAt_coe_iff.mp ((Sp.regAt_toRingHom _).comp regAt_subtype_val)
public def ptHomeo (ι : R →+* ℂ) (A : Type) [CommRing A] [Algebra R A] :
    Sol ι A ≃ₜ (Sp.map (algebraMap R A)).An (Sp.pt ι) where
  toEquiv := ptEquiv ι A
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv (k := .hol) _).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv_symm (k := .hol) _).continuousAt
theorem regAt_ptHomeo (x : Sol ι A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (ptHomeo ι A) x := regAt_ptEquiv _
theorem regAt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (ptHomeo ι A).symm x := regAt_ptEquiv_symm _
@[simp]
theorem ptHomeo_apply_val (x : Sol ι A) :
    (ptHomeo ι A x).val = x.pt := rfl
@[simp]
theorem pt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    ((ptHomeo ι A).symm x).pt = x.val :=
  pt_ofPt x.val x.property
@[simp]
theorem ptHomeo_symm_apply_apply (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) (a : A) :
    (ptHomeo ι A).symm x a = x.val.toRingHom a := rfl
end OAI.NumberTheory.Transcendence.Sol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Analytic ===
section
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
open AlgebraicGeometry
theorem holIsoAt_restrict {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] {ι : R →+* ℂ} (p : Sol ι B) :
    HolIsoAt (restrict A) p := by
  have : Etale (Sp.map (algebraMap A B)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have w : CategoryTheory.CategoryStruct.comp (Sp.map (algebraMap A B))
      (Sp.map (algebraMap R A)) = Sp.map (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R A B, Sp.map_comp]
  have hb : HolIsoAt (ptHomeo ι B) p :=
    .ofHomeomorph _ (regAt_ptHomeo _) (regAt_ptHomeo_symm _)
  have ha : HolIsoAt (ptHomeo ι A) (restrict A p) :=
    .ofHomeomorph _ (regAt_ptHomeo _) (regAt_ptHomeo_symm _)
  rw [← ha.postcomp_iff (continuous_restrict A).continuousAt]
  refine (((Sp.map _).holIsoAt_an w _).comp hb).congr (.of_forall fun q => ?_)
  apply Subtype.ext
  exact (pt_comp q (IsScalarTower.toAlgHom R A B)).symm
theorem isCoveringMap_restrict {R : Type} [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] [Module.Finite A B] {ι : R →+* ℂ} :
    IsCoveringMap (restrict A (ι := ι) (B := B)) :=
  fun x => (isProperMap_restrict A).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_restrictFiber B y)
    (HolIsoAt.isLocalHomeomorph (holIsoAt_restrict A)).isLocalHomeomorphOn x (Set.mem_univ x)
end OAI.NumberTheory.Transcendence.Sol
namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]
namespace Line
variable (L : Line k) (ι : k →+* ℂ)
lemma eval_isUnit_coe (z : U (L.poles ι)) : IsUnit (L.d.eval₂ ι z.val) :=
  isUnit_iff_ne_zero.mpr (mt (L.mem_poles ..).mpr z.property)
lemma regAt_eval_coe {r : Reg} (z : U (L.poles ι)) :
    RegAt r (fun w => L.eval ι w.val (L.eval_isUnit_coe ι w)) z := by
  rw [← Sol.regAt_restrict_iff (Submonoid.powers L.d)]
  refine ((Sol.regAt_polynomialEquiv_symm ι _).comp regAt_subtype_val).congr ?_
  exact .of_forall fun w => Sol.ext fun f => by
    rw [Function.comp_apply, Sol.polynomialEquiv_symm_apply, Function.comp_apply,
      Sol.restrict_apply, L.sol_poly, L.eval_t]
public def solEquiv : Sol ι L.R ≃ₜ U (L.poles ι) where
  toFun p := ⟨p L.t, mt (L.mem_poles ..).mp (L.eval_isUnit p).ne_zero⟩
  invFun w := L.eval ι w.val (L.eval_isUnit_coe ι w)
  left_inv _ := L.sol_ext (L.eval_t ..)
  right_inv _ := Subtype.ext (L.eval_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (L.regAt_eval_coe (r := .hol) ι z).continuousAt
@[simp] lemma coe_solEquiv (p : Sol ι L.R) : (L.solEquiv ι p : ℂ) = p L.t := rfl
lemma solEquiv_symm_apply (z : U (L.poles ι)) :
    (L.solEquiv ι).symm z = L.eval ι z.val (L.eval_isUnit_coe ι z) := rfl
lemma regAt_solEquiv {r : Reg} (p : Sol ι L.R) : RegAt r (L.solEquiv ι) p :=
  regAt_subtype.mpr (Sol.regAt_apply _ _)
lemma regAt_solEquiv_symm {r : Reg} (z : U (L.poles ι)) :
    RegAt r (L.solEquiv ι).symm z :=
  L.regAt_eval_coe _ _
lemma holIsoAt_solEquiv (p : Sol ι L.R) : HolIsoAt (L.solEquiv ι) p :=
  .ofHomeomorph _ (L.regAt_solEquiv ..) (L.regAt_solEquiv_symm ..)
end Line
namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)
lemma holIsoAt_proj (p : A.Pt ι) : HolIsoAt (A.proj ι) p :=
  (L.holIsoAt_solEquiv ι _).comp (Sol.holIsoAt_restrict L.R p)
lemma holIsoAt_z (p : A.Pt ι) : HolIsoAt A.z p :=
  (HolIsoAt.subtype_val ((isOpen_U _).mem_nhds (A.proj ι p).property)).comp (A.holIsoAt_proj ι p)
lemma isProperMap_proj : IsProperMap (A.proj ι) :=
  (L.solEquiv ι).isProperMap.comp (Sol.isProperMap_restrict L.R)
theorem isCoveringMap : IsCoveringMap (A.proj ι) :=
  (Sol.isCoveringMap_restrict L.R).homeomorph_comp (L.solEquiv ι)
lemma isLocalHomeomorph_z : IsLocalHomeomorph (A.z (ι := ι)) :=
  HolIsoAt.isLocalHomeomorph (A.holIsoAt_z ι)
public def chart (x : A.Pt ι) : Chart (A.Pt ι) ℂ :=
  (A.holIsoAt_z ι x).exists_chart.choose
lemma mem_chart_source (x : A.Pt ι) : x ∈ (A.chart ι x).source :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.1
lemma coe_chart (x : A.Pt ι) : ⇑(A.chart ι x) = A.z :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.2
lemma chart_apply (x y : A.Pt ι) : A.chart ι x y = A.z y :=
  congrFun (A.coe_chart ι x) y
lemma z_chart_symm (x : A.Pt ι) {w : ℂ} (hw : w ∈ (A.chart ι x).target) :
    A.z ((A.chart ι x).symm w) = w :=
  (A.chart_apply ..).symm.trans ((A.chart ι x).right_inv hw)
lemma z_mem_chart_target (x : A.Pt ι) : A.z x ∈ (A.chart ι x).target := by
  rw [← A.chart_apply ι x x]
  exact (A.chart ι x).map_source (A.mem_chart_source ι x)
lemma chart_symm_z (x : A.Pt ι) : (A.chart ι x).symm (A.z x) = x := by
  rw [← A.chart_apply ι x x]
  exact (A.chart ι x).left_inv (A.mem_chart_source ι x)
variable {ι}
lemma regAt_z_iff {X : Type*} [TopologicalSpace X] [Plots X]
    {s : X → A.Pt ι} {x : X} (hs : ContinuousAt s x) {r : Reg} :
    RegAt r (A.z ∘ s) x ↔ RegAt r s x :=
  (A.holIsoAt_z ι _).holImmersionAt.regAt_comp_iff hs
lemma analyticAt_eval {s : ℂ → A.Pt ι} {x : ℂ} (hs : ContinuousAt s x)
    (hz : AnalyticAt ℂ (A.z ∘ s) x) (a : A) :
    AnalyticAt ℂ (fun w => s w a) x :=
  ((Sol.regAt_apply _ a).comp ((A.regAt_z_iff hs).mp (holAt_iff.mpr hz))).analyticAt
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Fields.Core ===
section
section
noncomputable section
universe u v w
open Set Function Cardinal
namespace IntermediateField
variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']
public def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F
section
variable (K s)
theorem adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]
theorem le_adjoinSet : K ≤ K.adjoinSet s := by rw [adjoinSet_eq]; exact le_sup_left
theorem subset_adjoinSet : s ⊆ K.adjoinSet s := subset_adjoin K s
@[simp] theorem adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]
@[simp] theorem adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]
@[simp] theorem adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]
theorem map_adjoinSet (f : E →ₐ[F] E') :
    (K.adjoinSet s).map f = (K.map f).adjoinSet (f '' s) := by
  rw [adjoinSet_eq, adjoinSet_eq, map_sup, adjoin_map]
end
theorem adjoinSet_le_iff : K.adjoinSet s ≤ L ↔ K ≤ L ∧ s ⊆ L := by
  rw [adjoinSet_eq, sup_le_iff, adjoin_le_iff]
theorem adjoinSet_mono (h : K ≤ L) (hst : s ⊆ t) : K.adjoinSet s ≤ L.adjoinSet t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..), hst.trans (subset_adjoinSet ..)⟩
theorem adjoinSet_union (K : IntermediateField F E) (s t : Set E) :
    K.adjoinSet (s ∪ t) = (K.adjoinSet s).adjoinSet t := by
  simp only [adjoinSet_eq, adjoin_union, sup_assoc]
section
variable {I J : Type*} {a : I → E} {b : J → E}
variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')
theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j
theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]
theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h
theorem ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
theorem ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)
theorem _root_.AlgebraicIndependent.mono_base (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (inclusion hKL).toRingHom (fun _ => rfl) h
theorem ai_sum_comm : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)
theorem ai_sum_iff : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b := by
  rw [ai_sum_comm, AlgebraicIndependent.sumElim_iff, algebraicIndependent_adjoin_iff]
theorem ai_sum_iff' : AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent (K.adjoinSet (range a)) b :=
  ai_sum_iff
end
public def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F
theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff
theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩
theorem acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E
theorem _root_.IsAlgebraic.mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))
theorem ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl, fun h => h.algebraicClosure⟩
@[simp] theorem acl_acl (K : IntermediateField F E) : K.acl.acl = K.acl := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)
theorem acl_le_acl : K.acl ≤ L.acl ↔ K ≤ L.acl :=
  ⟨le_trans K.le_acl, fun h => L.acl_acl ▸ acl_mono h⟩
theorem map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)
theorem map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h
theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2
theorem isAlgebraic_iff_mem [IsAlgClosed K] : IsAlgebraic K x ↔ x ∈ K := by
  rw [← mem_acl, acl_eq_self]
public instance (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K
theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this
theorem isAlgClosed_map (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv
theorem map_acl (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed E] :
    K.acl.map f = (K.map f).acl := by
  have := isAlgClosed_map f K.acl
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f K.le_acl)).trans_eq (acl_eq_self _))
theorem acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA
theorem mem_directed_iSup : x ∈ iSup A ↔ ∃ i, x ∈ A i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hA, mem_iUnion]
  rfl
theorem exists_of_finite_mem {J : Type*} [Finite J] (a : J → E) (h : ∀ j, a j ∈ iSup A) :
    ∃ i, ∀ j, a j ∈ A i := by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i, hi⟩ := hA.finite_le f
  exact ⟨i, fun j => hi j (hf j)⟩
theorem ai_iSup {J : Type*} {a : J → E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i, AlgebraicIndependent (A i) a := by
  refine ⟨fun h i => h.mono_base (le_iSup ..), fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_finite_mem hA (fun x : p.coeffs => x.1.1) (fun x => x.1.2)
  let f := (inclusion (le_iSup A i)).toRingHom
  have hm : p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x, hi ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp), map_zero]
theorem mem_acl_iSup : x ∈ (iSup A).acl ↔ ∃ i, x ∈ (A i).acl := by
  rw [← not_iff_not, not_exists]
  simp only [mem_acl, ← Transcendental.eq_def, ← algebraicIndependent_iff_transcendental,
    ai_iSup hA]
end
section
variable {ι : Type*} {a : ι → E}
theorem adjoinSet_finite (K : IntermediateField F E) (a : ι → E) :
    K.adjoinSet (range a) = ⨆ t : Finset ι, K.adjoinSet (a '' t) := by
  let f := fun t : Finset ι => K.adjoinSet (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅), ?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i, rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i, Finset.mem_singleton_self _, rfl⟩)
theorem mem_acl_adjoinSet_range : x ∈ (K.adjoinSet (range a)).acl ↔
    ∃ t : Finset ι, x ∈ (K.adjoinSet (a '' t)).acl := by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))
end
open AlgebraicIndependent
public def relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L : Set E))
variable {I : Type u} {a : I → E}
theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff
theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]
theorem matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl : Set E) :=
  matroid_closure
theorem mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    #I ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)
theorem trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg
theorem trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)
theorem relDegree_eq_cRk (K L : IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]
theorem relDegree_le (h : L ≤ (K ⊔ M).acl) : K.relDegree L ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h
theorem relDegree_mono (h : L ≤ M) : K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))
@[simp] theorem relDegree_sup (K L : IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)
@[simp] theorem relDegree_acl (K L : IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)
theorem relDegree_adjoinSet (K : IntermediateField F E) (s : Set E) :
    K.relDegree (K.adjoinSet s) = Algebra.trdeg K (adjoin K s) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]; rfl
theorem relDegree_top (K : IntermediateField F E) :
    K.relDegree ⊤ = Algebra.trdeg K E := by
  rw [relDegree_eq_cRk, ← matroid_cRank_eq, ← Matroid.cRk_ground,
    matroid_e, coe_top]
theorem relDegree_anti (h : K ≤ L.acl) : L.relDegree M ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk ((ai_acl_iff.mpr (matroid_indep.mp hs.indep)).mono_base h)
      (fun i => hs.subset i.2)
@[simp] theorem acl_relDegree (K L : IntermediateField F E) :
    K.acl.relDegree L = K.relDegree L :=
  le_antisymm (relDegree_anti (K.le_acl.trans (le_acl _))) (relDegree_anti le_rfl)
theorem relDegree_eq_zero : K.relDegree L = 0 ↔ L ≤ K.acl := by
  rw [relDegree, trdeg_eq_zero_iff, isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl
@[simp] theorem relDegree_self (K : IntermediateField F E) : K.relDegree K = 0 :=
  relDegree_eq_zero.mpr K.le_acl
theorem bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
theorem relDegree_of_le (h : K ≤ L) :
    K.relDegree L = Algebra.trdeg K (extendScalars h) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk, coe_extendScalars]
private theorem tower_aux (h : K ≤ L) :
    Algebra.trdeg F K + K.relDegree L = Algebra.trdeg F L := by
  haveI : FaithfulSMul K (extendScalars h) := (faithfulSMul_iff_algebraMap_injective K (extendScalars h)).mpr (algebraMap K (extendScalars h)).injective
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl
theorem relDegree_tower (h : K ≤ L) (h' : L ≤ M) :
    K.relDegree L + L.relDegree M = K.relDegree M := by
  rw [relDegree_of_le h, relDegree_of_le (h.trans h')]
  have hr : (extendScalars h).relDegree (extendScalars (h.trans h')) = L.relDegree M := by
    rw [relDegree_eq_cRk, relDegree_eq_cRk, coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')
theorem relDegree_add (K L M : IntermediateField F E) :
    K.relDegree L + (K ⊔ L).relDegree M = K.relDegree (L ⊔ M) := by
  have := relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup, relDegree_sup, sup_assoc, relDegree_sup] at this
theorem relDegree_triangle (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + L.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))
theorem relDegree_sup_le (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + K.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))
theorem le_acl_of_relDegree_le (h : K.relDegree (L ⊔ M) ≤ K.relDegree L)
    (fin : K.relDegree L < ℵ₀) : M ≤ (K ⊔ L).acl := by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add, add_comm]
theorem exists_ai_of_le_cRk (h : #I ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩
theorem trdeg_adjoin_le (F : Type*) [Field F] [Algebra F E] (a : I → E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ #I := by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le
theorem trdeg_adjoin_of_ai (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = #I :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))
theorem ai_of_le_trdeg [Finite I] (h : #I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb
theorem le_relDegree_iff :
    #I ≤ K.relDegree L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩
theorem relDegree_adjoinSet_le (K : IntermediateField F E) (a : I → E) :
    K.relDegree (K.adjoinSet (range a)) ≤ #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..
theorem relDegree_adjoinSet_of_ai (h : AlgebraicIndependent K a) :
    K.relDegree (K.adjoinSet (range a)) = #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h
theorem ai_of_le_relDegree [Finite I] (h : #I ≤ K.relDegree (K.adjoinSet (range a))) :
    AlgebraicIndependent K a := by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h
theorem mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl) : #I ≤ K.relDegree L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩
theorem relDegree_le_mk (h : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L ≤ #I :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)
theorem relDegree_of_basis (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl)
    (hs : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L = #I :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)
theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure
theorem exists_basis_subset' (K : IntermediateField F E) (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent K ((↑) : t → E) ∧ s ⊆ (K.adjoinSet t).acl :=
  exists_basis_subset K s
theorem exists_rel_basis (K L : IntermediateField F E) :
    ∃ (I : Type u) (a : I → E), AlgebraicIndependent K a ∧ (∀ i, a i ∈ L) ∧
      L ≤ (K.adjoinSet (range a)).acl ∧ K.relDegree L = #I := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset' K L
  have he : L ≤ (K.adjoinSet (range ((↑) : t → E))).acl := by rw [Subtype.range_coe]; exact hs
  exact ⟨t, _, hi, fun x => ht x.2, he, relDegree_of_basis hi
    (fun x => (show L ≤ (K ⊔ L).acl from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩
theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩
theorem exists_tb_sum {J : Type*} {b : J → E} (h : AlgebraicIndependent F b) :
    ∃ s : Set E, IsTranscendenceBasis F (Sum.elim b ((↑) : s → E)) := by
  obtain ⟨s, _, hi, hs⟩ := exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s, tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h, hi⟩, ?_⟩⟩
  rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
  exact top_unique hs
theorem relDegree_map {B : Type u} [Field B] [Algebra F B]
    (f : E →ₐ[F] B) (K L : IntermediateField F E) :
    (K.map f).relDegree (L.map f) = K.relDegree L := by
  obtain ⟨I, a, ha,hm,hs,hr⟩ := exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i, hm i, rfl⟩
  rw [range_comp, ← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)
theorem _root_.AlgebraicIndependent.replace_finite [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)
theorem _root_.AlgebraicIndependent.replace_blocks {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    (ha.comp ((↑) : t → I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)
theorem _root_.AlgebraicIndependent.replace_singletons {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩
end IntermediateField
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Fields.Automorphism ===
section
section
noncomputable section
open Function Set IntermediateField Cardinal
universe u v
namespace OAI.NumberTheory.Transcendence.Fields
variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}
theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..
theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)
theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩
theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩
theorem algHom_trdeg [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp h
  obtain ⟨f, _⟩ := exists_algHom_tb hs (ht.1.comp e e.injective)
  exact ⟨f⟩
private theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm
variable [IsAlgClosed E]
theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩
theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl
theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)
theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩
theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩
variable (F)
theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y
variable {F}
theorem fixed_iff_mem [CharZero E] (K : IntermediateField F E) (x : E) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ↔ x ∈ K := by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩
theorem exists_auto_eqOn (f : E →ₐ[F] E) {s : Set E} (h : s.Finite) :
    ∃ σ : E ≃ₐ[F] E, EqOn σ f s := by
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ, fun _ hx => hσ ⟨_, subset_adjoin _ _ hx⟩⟩
theorem isAlgebraic_of_countable_orbit [Uncountable E] (x : E)
    (h : (range fun σ : E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x := by
  by_contra hx
  let s := range fun σ : E ≃ₐ[F] E => σ x
  have hcover : Set.univ ⊆ s ∪ ((· - x) '' s) := by
    intro y _
    by_cases hy : IsAlgebraic F y
    · right
      exact ⟨y + x, exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)), add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)
end OAI.NumberTheory.Transcendence.Fields
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Fields.TopAuto ===
section
section
noncomputable section
open Set Function IntermediateField Filter Polynomial
open scoped Topology
namespace OAI.NumberTheory.Transcendence
theorem Fields.exists_extend_qbar (σ : GQ) :
    ∃ τ : Gal(ℂ/ℚ), ∀ x : qbar, τ x = σ x := by
  apply Fields.exists_extend (qbar.val.comp σ.toAlgHom)
  left
  rw [trdeg_eq_zero]
  exact Cardinal.aleph0_pos
theorem galRes_surjective : Surjective galRes := by
  intro σ
  obtain ⟨τ, hτ⟩ := Fields.exists_extend_qbar σ
  refine ⟨τ, AlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [coe_galRes, hτ]
namespace Fields
section Limit
variable {F : Type*} [Field F] [Algebra F ℂ] {I : Type*} (l : Ultrafilter I)
  (σ : I → ℂ →+* ℂ)
private theorem converges_isAlgebraic
    (h : ∀ x : F, Tendsto (fun i => σ i (algebraMap F ℂ x)) l (𝓝 (algebraMap F ℂ x)))
    (y : ℂ) (hy : IsAlgebraic F y) :
    ∃ z, Tendsto (fun i => σ i y) l (𝓝 z) := by
  obtain ⟨q, hq, hr⟩ := hy.isIntegral
  let p := q.map (algebraMap F ℂ)
  have hp : p.Monic := hq.map _
  have hp' : p.IsRoot y := by rw [IsRoot.def, eval_map]; exact hr
  have ht : Tendsto (fun i => (p.map (σ i)).cauchyBound) l (𝓝 p.cauchyBound) := by
    simp only [cauchyBound, hp.natDegree_map, (hp.map _).leadingCoeff, hp.leadingCoeff,
      nnnorm_one, div_one, coeff_map]
    refine (Tendsto.finset_sup_nhds_apply ?_).add tendsto_const_nhds
    intro n _
    rw [show p.coeff n = algebraMap F ℂ (q.coeff n) from coeff_map ..]
    exact (h _).nnnorm
  obtain ⟨R, hR⟩ := exists_gt p.cauchyBound
  have hb : ∀ᶠ i in (l : Filter I), σ i y ∈ Metric.closedBall (0 : ℂ) R := by
    filter_upwards [ht.eventually (gt_mem_nhds hR)] with i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    exact_mod_cast ((hp'.map (f := σ i)).norm_lt_cauchyBound (hp.map _).ne_zero).le.trans hi.le
  obtain ⟨z, _, hz⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall _ _)
    (l.map (fun i => σ i y)) hb
  exact ⟨z, hz⟩
theorem limit_equiv [Algebra.IsAlgebraic F ℂ]
    (h : ∀ x : F, Tendsto (fun i => σ i (algebraMap F ℂ x)) l (𝓝 (algebraMap F ℂ x))) :
    ∃ τ : ℂ ≃ₐ[F] ℂ, ∀ y, Tendsto (fun i => σ i y) l (𝓝 (τ y)) := by
  choose f hf using fun y => converges_isAlgebraic l σ h y (Algebra.IsAlgebraic.isAlgebraic y)
  let g : ℂ →ₐ[F] ℂ :=
    { toFun := f
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (.of_forall fun _ => map_zero _)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (.of_forall fun _ => map_one _)
      map_add' := fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).add (hf y))
        (.of_forall fun _ => map_add ..)
      map_mul' := fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y))
        (.of_forall fun _ => map_mul ..)
      commutes' := fun x => tendsto_nhds_unique (hf _) (h x) }
  exact ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), hf⟩
end Limit
variable {F : Type*} [Field F] [Algebra F ℂ] {x : ℂ}
private theorem lift_near (hx : Transcendental F x) [Algebra.IsAlgebraic F⟮x⟯ ℂ]
    (U : Set (ℂ → ℂ)) (hU : U ∈ 𝓝 id)
    (y : ℕ → ℂ) (hy : Tendsto y atTop (𝓝 x)) (ht : ∀ n, Transcendental F (y n)) :
    ∃ n, ∃ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) ∈ U ∧ σ x = y n := by
  choose σ hσ using fun n => exists_auto_transcendental hx (ht n)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hlim (a : ℂ) (ha : a ∈ F⟮x⟯) : Tendsto (fun n => σ n a) l (𝓝 a) := by
    induction ha using adjoin_induction with
    | mem a ha =>
      rcases mem_singleton_iff.mp ha with rfl
      simp_rw [hσ]
      exact hy.mono_left (Ultrafilter.of_le _)
    | algebraMap a => simp
    | add _ _ _ _ ih jh => simp_rw [map_add]; exact ih.add jh
    | mul _ _ _ _ ih jh => simp_rw [map_mul]; exact ih.mul jh
    | inv a _ ih =>
      by_cases h : a = 0
      · simp [h]
      simp_rw [map_inv₀]
      exact ih.inv₀ h
  obtain ⟨τ, hτ⟩ := limit_equiv (F := F⟮x⟯) l
    (fun n => (σ n).toRingEquiv.toRingHom) (fun a => hlim _ a.2)
  have he : Tendsto (fun n y => σ n (τ.symm y)) l (𝓝 id) := by
    refine tendsto_pi_nhds.mpr fun y => ?_
    have h := hτ (τ.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨n, hn⟩ := (he.eventually hU).exists
  refine ⟨n, (τ.symm.restrictScalars F).trans (σ n), hn, ?_⟩
  change σ n (τ.symm x) = _
  have h : τ.symm x = x := τ.symm.commutes ⟨x, mem_adjoin_simple_self _ _⟩
  rw [h, hσ]
private theorem exists_complement (hx : Transcendental F x) :
    ∃ K : IntermediateField F ℂ, Transcendental K x ∧ Algebra.IsAlgebraic K⟮x⟯ ℂ := by
  let a : Unit → ℂ := fun _ => x
  have ha : AlgebraicIndependent F a := (algebraicIndependent_singleton_iff ()).mpr hx
  obtain ⟨t, ht⟩ := exists_tb_sum ha
  let b := ((↑) : t → ℂ)
  let K := adjoin F (range b)
  have hx' : AlgebraicIndependent K a := (ai_sum_iff.mp (ai_sum_comm.mp ht.1)).2
  refine ⟨K, (algebraicIndependent_singleton_iff ()).mp hx', ?_⟩
  have he : ((K⟮x⟯).restrictScalars F).acl = ⊤ := by
    rw [← (tb_iff.mp ht).2, Set.Sum.elim_range]
    change ((adjoin F (range b))⟮x⟯ |>.restrictScalars F).acl =
      (adjoin F (range a ∪ range b)).acl
    rw [adjoin_adjoin_left, union_comm, show range a = {x} by simp [a]]
  exact ⟨fun z => mem_acl.mp (show z ∈ ((K⟮x⟯).restrictScalars F).acl by rw [he]; trivial)⟩
theorem isAlgebraic_of_countable_orbit_nhds (s : Set ℂ) (hs : s.Countable)
    (h : ∀ᶠ f in 𝓝 (id : ℂ → ℂ), ∀ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) = f → σ x ∈ s) :
    IsAlgebraic F x := by
  by_contra hx
  obtain ⟨K, hx', hK⟩ := exists_complement hx
  let S := ⋃ n : ℕ, (fun y => (y - x) * (n + 1 : ℂ)) '' s
  have hS : S.Countable := countable_iUnion fun _ => hs.image _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  apply not_countable_univ (α := ℂ)
  refine (hS.union (hS.image Neg.neg)).mono ?_
  intro z _
  have hex (w : ℂ) : ∃ y, Transcendental K y ∧ (y - x = w ∨ y - x = -w) := by
    by_cases hp : IsAlgebraic K (x + w)
    · refine ⟨x - w, fun hm => hx' ?_, Or.inr (by ring)⟩
      apply mem_acl.mp
      rw [show x = ((x + w) + (x - w))/2 by ring]
      exact K.acl.div_mem (mem_acl.mpr (hp.add hm)) (by simp)
    · exact ⟨x + w, hp, Or.inl (by ring)⟩
  choose y ht hy using fun n : ℕ => hex (z / (n + 1 : ℂ))
  have hlim : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : (fun n => ‖y n - x‖) = fun n : ℕ => ‖z / (n + 1 : ℂ)‖ := by
      ext n
      rcases hy n with e | e <;> simp only [e, norm_neg]
    rw [e]
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul z).norm
  let U := { f | ∀ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) = f → σ x ∈ s }
  obtain ⟨n, σ, hσ, he⟩ := lift_near hx' U h y hlim ht
  have hm : y n ∈ s := by
    rw [← he]
    exact hσ (σ.restrictScalars F) rfl
  have hz : (y n - x) * (n + 1 : ℂ) ∈ S := mem_iUnion.mpr ⟨n, _, hm, rfl⟩
  have dne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases hy n with e | e
  · left; rwa [e, div_mul_cancel₀ _ dne] at hz
  · right
    rw [e, neg_mul, div_mul_cancel₀ _ dne] at hz
    exact ⟨-z, hz, neg_neg z⟩
end Fields
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.GalRel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Set Function Filter Topology
namespace Sol
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}
public def Conj (σ : Gal(ℂ/ℚ)) (x : Sol ι A) (x' : Sol ι' A) : Prop :=
  ∀ a, σ (x a) = x' a
theorem Conj.base (h : Conj σ x x') (r : R) : σ (ι r) = ι' r := by
  simpa using h (algebraMap R A r)
theorem Conj.one (x : Sol ι A) : Conj 1 x x := fun _ => rfl
theorem Conj.inv (h : Conj σ x x') : Conj (σ⁻¹) x' x := by
  intro a; rw [← h]; exact σ.symm_apply_apply _
theorem Conj.trans (h : Conj σ x x') (h' : Conj τ x' x'') :
    Conj (τ * σ) x x'' :=
  fun a => (congrArg τ (h a)).trans (h' a)
public def conj (σ : Gal(ℂ/ℚ)) (h : ∀ r, σ (ι r) = ι' r) : Sol ι A ≃ Sol ι' A where
  toFun x := (x.map σ).ofEq (RingHom.ext h)
  invFun x' := (x'.map σ.symm).ofEq (RingHom.ext (fun r => by
    change σ.symm (ι' r) = _
    rw [← h, σ.symm_apply_apply]))
  left_inv _ := ext fun _ => σ.symm_apply_apply _
  right_inv _ := ext fun _ => σ.apply_symm_apply _
@[simp] theorem conj_apply (h) (x : Sol ι A) (a) :
    conj (ι' := ι') σ h x a = σ (x a) := rfl
@[simp] theorem Conj.conj (σ : Gal(ℂ/ℚ)) (h) (x : Sol ι A) :
    Conj σ x (Sol.conj (ι' := ι') σ h x) := fun _ => rfl
theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h
end Sol
namespace Curves
public structure FinEt (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra k carrier]
  [alg₀ : Algebra A carrier]
  [tower : IsScalarTower k A carrier]
  [etale : Algebra.Etale A carrier]
  [finite : Module.Finite A carrier]
public instance _mtInst_39 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → CommRing.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.ring
public instance _mtInst_40 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → Algebra.{0, 0} k self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.alg
public instance _mtInst_41 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → Algebra.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.alg₀
public instance _mtInst_42 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), IsScalarTower.{0, 0, 0} k A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tower
public instance _mtInst_43 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), Algebra.Etale.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.etale
public instance _mtInst_44 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), Module.Finite.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.finite
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}
namespace FinEt
public instance : CoeSort (FinEt k A) Type := ⟨carrier⟩
public def of (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B] :
    FinEt k A :=
  letI := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  { carrier := B
    tower := IsScalarTower.of_algebraMap_eq (fun _ => rfl) }
variable (B : FinEt k A)
public abbrev proj (ι : k →+* ℂ) : C(Sol ι B, Sol ι A) := Sol.restrictC A
theorem proj_finCovering (ι : k →+* ℂ) : FinCovering (B.proj ι) :=
  ⟨Sol.isCoveringMap_restrict _, Sol.finite_restrictFiber B⟩
public abbrev Fiber (x : Sol ι A) := Sol x.toRingHom B
public def fiberEquiv (x : Sol ι A) : Pfiber (B.proj ι) x ≃ B.Fiber x :=
  Sol.restrictFiberEquiv _ _
public instance (x : Sol ι A) : Finite (B.Fiber x) :=
  have := (B.proj_finCovering ι).finite x
  Finite.of_equiv _ (B.fiberEquiv x)
public def action (ι : k →+* ℂ) : PathAction (B.Fiber (ι := ι)) :=
  (Covering.action (B.proj_finCovering ι).covering).rename B.fiberEquiv
public def fiberIso (ι : k →+* ℂ) :
    (Covering.action (B.proj_finCovering ι).covering).Iso (B.action ι) :=
  (Covering.action (B.proj_finCovering ι).covering).renameIso B.fiberEquiv
public def tr (p : ProPath x y) : B.Fiber x ≃ B.Fiber y :=
  (B.action ι).proAct p
@[simp] theorem tr_refl (x : Sol ι A) : B.tr (.refl x) = .refl _ :=
  (B.action ι).proAct_refl
@[simp] theorem tr_symm (p : ProPath x y) : B.tr p.symm = (B.tr p).symm :=
  (B.action ι).proAct_symm p
@[simp] theorem tr_trans (p : ProPath x y) (q : ProPath y z) (u : B.Fiber x) :
    B.tr (p.trans q) u = B.tr q (B.tr p u) :=
  (B.action ι).proAct_trans p q u
theorem lc (x y : Sol ι A) (u : B.Fiber x) :
    IsLocallyConstant (fun p : ProPath x y => B.tr p u) :=
  (B.action ι).lc u
public def point (u : B.Fiber x) : Sol ι B :=
  ((B.fiberEquiv x).symm u).val
@[simp] theorem point_apply (u : B.Fiber x) (a) : B.point u a = u a := rfl
theorem proj_point (u : B.Fiber x) : B.proj ι (B.point u) = x :=
  ((B.fiberEquiv x).symm u).property
theorem tr_eq_iff (p : ProPath x y) (u : B.Fiber x) (v : B.Fiber y) :
    B.tr p u = v ↔ ∃ q : ProPath (B.point u) (B.point v),
      q.map (B.proj ι) = p.cast (B.proj_point u) (B.proj_point v) := by
  have := (B.proj_finCovering ι).finite x
  rw [← ((B.fiberIso ι).symm.e y).injective.eq_iff, tr, ← (B.fiberIso ι).symm.proAct,
    Covering.proAct_eq_iff]
  rfl
theorem tr_natural {k₂ A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂] (D : FinEt k₂ A₂)
    {ι₂ : k₂ →+* ℂ} (f : C(Sol ι A, Sol ι₂ A₂))
    (φ : A₂ →+* A) (hf : ∀ x a, f x a = x (φ a))
    (ψ : D →+* B) (hψ : ∀ a, ψ (algebraMap A₂ D a) = algebraMap A B (φ a))
    (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber (f x)) (h : ∀ b, v b = u (ψ b)) (b : D) :
    D.tr (p.map f) v b = B.tr p u (ψ b) := by
  let r x (u : B.Fiber x) : D.Fiber (f x) :=
    ⟨u.toRingHom.comp ψ, fun a => by simp [hψ, hf]⟩
  let g : C(Sol ι B, Sol ι₂ D) :=
    ⟨fun a => D.point (r (B.proj ι a) (B.fiberEquiv _ ⟨a,rfl⟩)),
      (Sol.continuous_iff _).mpr fun d => Sol.continuous_apply (ψ d)⟩
  have hg a : D.proj ι₂ (g a) = f (B.proj ι a) := D.proj_point _
  obtain ⟨q,hq⟩ := (B.tr_eq_iff p u _).mp rfl
  rw [show v = r x u from Sol.ext h]
  have e : D.tr (p.map f) (r x u) = r y (B.tr p u) := by
    refine (D.tr_eq_iff ..).mpr ⟨q.map g, ?_⟩
    erw [← ProPath.map_comp, ProPath.map_congr q
      (f := (D.proj ι₂).comp g) (g := f.comp (B.proj ι)) hg, ProPath.map_comp,
      hq, ProPath.map_cast, ProPath.cast_cast]
    rfl
  exact DFunLike.congr_fun e b
theorem tr_comp {B D : FinEt k A} (f : D →ₐ[A] B) (p : ProPath x y) (u : B.Fiber x) :
    D.tr p (u.comp f) = (B.tr p u).comp f := by
  have h := B.tr_natural D (.id _) (.id _) (fun _ _ => rfl) _ (f.commutes) p u
    (u.comp f) (fun _ => rfl)
  rw [ProPath.map_id] at h
  exact Sol.ext h
open TensorProduct in
theorem baseChange (k₂ : Type) {A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂]
    (φ : A →+* A₂) :
    ∃ (D : FinEt k₂ A₂) (ψ : B →+* D), IsChange φ ψ := by
  let := φ.toAlgebra
  exact ⟨of k₂ A₂ (A₂ ⊗[A] B), _, IsChange.tensor A A₂ B⟩
end FinEt
namespace ProPath
public structure GalRel (σ : Gal(ℂ/ℚ)) (p : ProPath x y) (p' : ProPath x' y') : Prop where
  source : Sol.Conj σ x x'
  target : Sol.Conj σ y y'
  tr (B : FinEt k A) {u : B.Fiber x} {u' : B.Fiber x'} :
    Sol.Conj σ u u' → Sol.Conj σ (B.tr p u) (B.tr p' u')
namespace GalRel
variable {p : ProPath x y} {p' : ProPath x' y'}
theorem tr_conj (h : GalRel σ p p') (B : FinEt k A) (u : B.Fiber x) :
    B.tr p' (Sol.conj σ h.source u) = Sol.conj σ h.target (B.tr p u) :=
  Sol.ext fun b => (h.tr B (Sol.Conj.conj σ h.source u) b).symm
theorem one (p : ProPath x y) : GalRel 1 p p := by
  refine ⟨.one x, .one y, fun B u u' e => ?_⟩
  rw [show u = u' from Sol.ext e]
  exact .one _
theorem inv (h : GalRel σ p p') : GalRel (σ⁻¹) p' p := by
  refine ⟨h.source.inv, h.target.inv, fun B u u' e => ?_⟩
  exact (h.tr B (inv_inv σ ▸ e.inv)).inv
theorem mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A} {p'' : ProPath x'' y''}
    {τ : Gal(ℂ/ℚ)} (h : GalRel σ p p') (h' : GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source, h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩
theorem refl (hx : Sol.Conj σ x x') : GalRel σ (.refl x) (.refl x') :=
  ⟨hx,hx,by simp⟩
theorem trans {q : ProPath y z} {q' : ProPath y' z'}
    (h : GalRel σ p p') (h' : GalRel σ q q') :
    GalRel σ (p.trans q) (p'.trans q') := by
  refine ⟨h.source,h'.target,fun B u u' e => ?_⟩
  rw [FinEt.tr_trans, FinEt.tr_trans]
  exact h'.tr B (h.tr B e)
theorem symm (h : GalRel σ p p') : GalRel σ p.symm p'.symm := by
  refine ⟨h.target,h.source,fun B u u' e => ?_⟩
  rw [FinEt.tr_symm, FinEt.tr_symm]
  have : Sol.conj σ h.source ((B.tr p).symm u) = (B.tr p').symm u' := by
    apply (B.tr p').injective
    rw [h.tr_conj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Sol.ext e
  exact DFunLike.congr_fun this
theorem cast (h : GalRel σ p p') {a b : Sol ι A} {a' b' : Sol ι' A}
    (ha : a = x) (hb : b = y) (ha' : a' = x') (hb' : b' = y') :
    GalRel σ (p.cast ha hb) (p'.cast ha' hb') := by subst_vars; exact h
theorem map (h : GalRel σ p p')
    {l R : Type} [Field l] [CommRing R] [Algebra l R] {j j' : l →+* ℂ}
    (φ : R →+* A)
    {f : C(Sol ι A, Sol j R)} {f' : C(Sol ι' A, Sol j' R)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a)) :
    GalRel σ (p.map f) (p'.map f') := by
  refine ⟨fun a => by rw [hf,hf']; exact h.source _,
    fun a => by rw [hf,hf']; exact h.target _, fun D u u' e d => ?_⟩
  obtain ⟨B,ψ,hψ⟩ := D.baseChange k φ
  let v : B.Fiber x :=
    (hψ.sol x.toRingHom).symm (u.ofEq (RingHom.ext (hf x)))
  have hv (b) : u b = v (ψ b) :=
    (hψ.sol_symm_apply x.toRingHom (u.ofEq (RingHom.ext (hf x))) b).symm
  have hv' (b) : u' b = Sol.conj σ h.source v (ψ b) := by rw [← e b, hv]; rfl
  rw [B.tr_natural D f φ hf ψ hψ.commutes p v u hv d,
    B.tr_natural D f' φ hf' ψ hψ.commutes p' _ u' hv' d, h.tr_conj]
  rfl
end GalRel
end ProPath
public class ProGalois : Prop where
  exists_unique {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι ι' : k →+* ℂ} {x y : Sol ι A} {x' y' : Sol ι' A}
    {σ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃! p' : ProPath x' y', ProPath.GalRel σ p p'
namespace ProPath
variable [ProGalois] [SmoothCurve k A]
theorem GalRel.unique {p : ProPath x y} {p' p'' : ProPath x' y'}
    (h : GalRel σ p p') (h' : GalRel σ p p'') : p' = p'' :=
  (ProGalois.exists_unique h.source h.target p).unique h h'
theorem finite_ext {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) :
    p = q := by
  refine (GalRel.one p).unique ⟨.one x,.one y,fun B u u' e => ?_⟩
  rw [h, show u = u' from Sol.ext e]
  exact .one _
theorem continuous_of_tr {X : Type*} [TopologicalSpace X] {g : X → ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), Continuous fun t => B.tr (g t) u) :
    Continuous g := by
  let r (p : ProPath x y) (B : FinEt k A) (u : B.Fiber x) := B.tr p u
  have hr : Continuous r :=
    continuous_pi (fun B => continuous_pi fun u => (B.lc _ _ u).continuous)
  have he : Injective r :=
    fun _ _ e => finite_ext (fun B u => congrFun (congrFun e B) u)
  exact (hr.isClosedEmbedding he).isEmbedding.continuous_iff.mpr
    (continuous_pi fun B => continuous_pi fun u => h B u)
theorem GalRel.continuous {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel (g t) (p t) (p' t)) (hc : Continuous p)
    (hx : ∀ (B : FinEt k A) (u : B.Fiber x),
      Continuous fun t => Sol.conj (g t) (h t).source u)
    (hy : ∀ (B : FinEt k A) (u : B.Fiber y),
      Continuous fun t => Sol.conj (g t) (h t).target u) :
    Continuous p' := by
  refine continuous_of_tr fun B u' => continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u,rfl⟩ := (Sol.conj (g t) (h t).source).surjective u'
  apply (hy B (B.tr (p t) u)).continuousAt.congr_of_eventuallyEq
  have : ∀ᶠ s in 𝓝 t, Sol.conj (g s) (h s).source u = Sol.conj (g t) (h t).source u :=
    by simpa [nhds_discrete, tendsto_pure] using (hx B u).tendsto t
  filter_upwards [this, (hc.tendsto t).eventually ((B.lc _ _ u).eventually_eq _)] with s e e'
  rw [← e, (h s).tr_conj, e']
variable (σ)
theorem GalRel.continuous_right {X : Type*} [TopologicalSpace X]
    {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel σ (p t) (p' t)) (hc : Continuous p) :
    Continuous p' := by
  rcases isEmpty_or_nonempty X with _|⟨⟨t⟩⟩
  · exact continuous_of_discreteTopology
  exact GalRel.continuous h hc
    (fun _ u => continuous_const (y := Sol.conj σ (h t).source u))
    (fun _ u => continuous_const (y := Sol.conj σ (h t).target u))
public def gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') : ProPath x y ≃ₜ ProPath x' y' where
  toFun p := (ProGalois.exists_unique hx hy p).exists.choose
  invFun q := (ProGalois.exists_unique hx.inv hy.inv q).exists.choose
  left_inv p := (ProGalois.exists_unique hx.inv hy.inv _).exists.choose_spec.unique
    ((ProGalois.exists_unique hx hy p).exists.choose_spec.inv)
  right_inv q := (ProGalois.exists_unique hx hy _).exists.choose_spec.unique
    (by simpa only [inv_inv] using (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec.inv)
  continuous_toFun := GalRel.continuous_right _
    (fun p => (ProGalois.exists_unique hx hy p).exists.choose_spec) continuous_id
  continuous_invFun := GalRel.continuous_right _
    (fun q => (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec) continuous_id
theorem galRel (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') (p : ProPath x y) :
    GalRel σ p (gal σ hx hy p) :=
  (ProGalois.exists_unique hx hy p).exists.choose_spec
variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h
theorem gal_eq_iff (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) (q : ProPath x' y') : gal σ hx hy p = q ↔ GalRel σ p q :=
  ⟨fun e => e ▸ galRel .., GalRel.gal_eq⟩
theorem gal_trans (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hz : Sol.Conj σ z z') (p : ProPath x y) (q : ProPath y z) :
    gal σ hx hz (p.trans q) = (gal σ hx hy p).trans (gal σ hy hz q) :=
  (galRel ..).unique ((galRel ..).trans (galRel ..))
theorem gal_one (p : ProPath x y) :
    gal 1 (.one x) (.one y) p = p :=
  (galRel ..).unique (.one _)
theorem symm_gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (gal σ hx hy).symm = gal (σ⁻¹) hx.inv hy.inv := by
  ext
  rfl
theorem gal_mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A}
    {τ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') (p : ProPath x y) :
    gal (τ * σ) (hx.trans hx') (hy.trans hy') p =
      gal τ hx' hy' (gal σ hx hy p) :=
  ((galRel ..).mul (galRel ..)).gal_eq
end ProPath
end Curves
namespace Sol
section
variable {R A T : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing T]
public def extend (x : Sol (RingHom.id R) A) (ι : R →+* T) : Sol ι A := x.map ι
@[simp] theorem extend_apply (x : Sol (RingHom.id R) A) (ι : R →+* T) (a) :
    x.extend ι a = ι (x a) := rfl
theorem conj_extend (x : Sol (RingHom.id R) A) {σ : Gal(ℂ/ℚ)} {ι ι' : R →+* ℂ}
    (e : ∀ r, σ (ι r) = ι' r) : Conj σ (x.extend ι) (x.extend ι') :=
  fun a => e (x a)
end
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}
public def Algebraic (x : Sol ι A) : Prop :=
  ∀ a, x a ∈ qbar
theorem algebraic_integral [Algebra.IsIntegral R A]
    (h : ∀ r, ι r ∈ qbar) (x : Sol ι A) : x.Algebraic := by
  let := ι.toAlgebra
  let := (ι.codRestrict qbar h).toAlgebra
  have : IsScalarTower R qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro a
  have : IsIntegral R (x a) :=
    (Algebra.IsIntegral.isIntegral a).map (equivAlgHom x)
  exact mem_algebraicClosure_iff.mpr ((this.tower_top (A := qbar)).isAlgebraic.restrictScalars ℚ)
theorem Algebraic.continuous_conj {X : Type*} [TopologicalSpace X] (hx : x.Algebraic)
    (g : X → Gal(ℂ/ℚ)) (hc : Continuous (galRes ∘ g))
    (h : ∀ t r, g t (ι r) = ι' r) :
    Continuous (fun t => Sol.conj (g t) (h t) x) := by
  refine (continuous_iff _).mpr (fun a => continuous_iff_continuousAt.mpr fun t => ?_)
  refine tendsto_nhds_of_eventually_eq ?_
  let u : qbar := ⟨x a,hx a⟩
  exact ((hc.tendsto t).eventually (eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic u) _)).mono (fun s e => by
      simpa only [Function.comp_apply, coe_galRes, conj_apply] using congrArg Subtype.val e)
theorem Algebraic.conj (hx : x.Algebraic) {x' : Sol ι' A} (h : Conj σ x x') :
    x'.Algebraic :=
  fun a => (h a) ▸ mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp (hx a)).algHom σ.toAlgHom)
theorem Conj.of_galRes_eq (hx : x.Algebraic)
    {x' : Sol ι' A} (h : Conj σ x x') {τ : Gal(ℂ/ℚ)} (e : galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e, coe_galRes]; exact h a)
theorem algebraic_extend {k : Type*} [Field k] [NumberField k] [Algebra k A]
    (x : Sol (RingHom.id k) A) (ι : k →+* ℂ) : (x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι, fun r => by simp⟩)
theorem conj_extend_fixed
    {K : IntermediateField ℚ ℂ} [NumberField K] [Algebra K A]
    (x : Sol (RingHom.id K) A)
    (h : galRes σ ∈ GK K) :
    Conj σ (x.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) :=
  conj_extend x (fun a => (galRes_mem_GK K).mp h _ a.property)
end Sol
namespace Curves
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}
theorem FinEt.algebraic (B : FinEt k A) (hx : x.Algebraic) (u : B.Fiber x) :
    Sol.Algebraic u :=
  Sol.algebraic_integral hx u
namespace ProPath
theorem GalRel.of_galRes_eq {p : ProPath x y} {p' : ProPath x' y'}
    (h : GalRel σ p p') (hx : x.Algebraic) (hy : y.Algebraic)
    (e : galRes τ = galRes σ) : GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e, h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩
variable [ProGalois] [SmoothCurve k A]
theorem continuous_gal {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) (hp : Continuous p) :
    Continuous (fun t => gal (g t) (hx' t) (hy' t) (p t)) :=
  GalRel.continuous (fun _ => galRel ..) hp
    (fun B u => (B.algebraic hx u).continuous_conj g hc hx')
    (fun B u => (B.algebraic hy u).continuous_conj g hc hy')
end ProPath
public def liftGQ (g : GQ) : Gal(ℂ/ℚ) := (galRes_surjective g).choose
@[simp] theorem galRes_liftGQ (g : GQ) : galRes (liftGQ g) = g :=
  (galRes_surjective g).choose_spec
theorem liftGQ_apply (g : GQ) (x : qbar) : liftGQ g (x : ℂ) = (g x : ℂ) := by
  rw [← coe_galRes, galRes_liftGQ]
namespace ProPath
section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {R : Type} [CommRing R] [Algebra K R]
    [ProGalois] [SmoothCurve K R]
public def galK (x y : Sol (RingHom.id K) R) (g : GK K) :
    ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) ≃ₜ ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) :=
  gal (liftGQ g)
    (x.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
    (y.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
variable (x y z : Sol (RingHom.id K) R)
theorem galK_rel (g : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)))
    (h : galRes σ = g) :
    GalRel σ p (galK x y g p) := by
  unfold galK
  exact (galRel ..).of_galRes_eq (x.algebraic_extend _) (y.algebraic_extend _)
    (by rw [galRes_liftGQ,h])
theorem galK_mul (g h : GK K) (p) :
    galK x y (h*g) p = galK x y h (galK x y g p) :=
  (galK_rel x y _ p (σ := liftGQ h * liftGQ g) (by simp)).unique
    ((galK_rel _ _ g p (galRes_liftGQ _)).mul (galK_rel _ _ h _ (galRes_liftGQ _)))
@[simp] theorem galK_one (p) : galK x y 1 p = p :=
  (galK_rel x y 1 p (σ := 1) (by simp)).unique (.one p)
theorem galK_trans (g : GK K) (p q) :
    galK x z g (p.trans q) = (galK x y g p).trans (galK y z g q) :=
  gal_trans _ _ _ _ _ _
theorem continuous_galK {X : Type*} [TopologicalSpace X] {g : X → GK K}
    {p : X → ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))}
    (hc : Continuous g) (hp : Continuous p) :
    Continuous (fun t => galK x y (g t) (p t)) := by
  exact continuous_gal (x.algebraic_extend _) (y.algebraic_extend _)
    (g := fun t => liftGQ (g t))
    (fun t => x.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (fun t => y.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (by simpa [Function.comp_def] using continuous_subtype_val.comp hc)
    hp
end
end ProPath
end Curves
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.ProBetti ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Series Function Matrix
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z : X}
section
variable {R S α β γ : Type u} {n : ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]
namespace PathBasis
variable (b : PathBasis X α)
theorem extendable_betti : ProPath.Extendable (b.betti R n : πpath x y → _) := by
  refine ProPath.extendable_of_hom
    ((magnusPrincipal R (.fin n)).comp (b.loops x).toMonoidHom)
    (fun p g => b.betti R n p * g.val) (fun p => continuous_const.mul continuous_subtype_val)
    (fun l p => (b.betti_trans l p).symm)
public def proBetti (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ) : ProPath x y → TWords R α n :=
  b.extendable_betti.extension
@[simp] theorem proBetti_of (p : πpath x y) :
    b.proBetti R n (.of p) = b.betti R n p := b.extendable_betti.extension_of _
theorem continuous_proBetti :
    Continuous (b.proBetti R n : ProPath x y → _) :=
  b.extendable_betti.continuous_extension
@[simp] theorem proBetti_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    b.proBetti R n (p.cast h k) = b.proBetti R n p := by subst_vars; rfl
@[simp] theorem aug_proBetti (p : ProPath x y) : aug (b.proBetti R n p) = 1 := by
  induction p using ProPath.induction
  · exact isClosed_eq (continuous_aug.comp b.continuous_proBetti) continuous_const
  · simp
theorem isUnit_proBetti (p : ProPath x y) : IsUnit (b.proBetti R n p) :=
  isUnit_of_aug_one (b.aug_proBetti p)
@[simp] theorem proBetti_refl (x : X) : b.proBetti R n (.refl x) = 1 := by
  rw [← ProPath.of_refl, proBetti_of, betti_refl]
@[simp] theorem proBetti_trans (p : ProPath x y) (q : ProPath y z) :
    b.proBetti R n (p.trans q) = b.proBetti R n q * b.proBetti R n p := by
  induction p, q using ProPath.induction₂
  · exact isClosed_eq (b.continuous_proBetti.comp ProPath.continuous_trans) ((b.continuous_proBetti.comp continuous_snd).mul (b.continuous_proBetti.comp continuous_fst))
  · rw [← ProPath.of_trans, proBetti_of, proBetti_of, proBetti_of, betti_trans]
@[simp] theorem proBetti_symm (p : ProPath x y) :
    b.proBetti R n p.symm = Ring.inverse (b.proBetti R n p) :=
  (b.isUnit_proBetti p).mul_left_cancel (by
    rw [← proBetti_trans, Ring.mul_inverse_cancel _ (b.isUnit_proBetti p)]; simp)
theorem map_proBetti {φ : R →+* S} (h : Continuous φ) (p : ProPath x y) :
    Series.map φ (b.proBetti R n p) = b.proBetti S n p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_map h).comp b.continuous_proBetti)
      b.continuous_proBetti
  · simp
@[simp] theorem trunc_proBetti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : ProPath x y) :
    trunc h (b.proBetti R n p) = b.proBetti R m p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_trunc h).comp b.continuous_proBetti) b.continuous_proBetti
  · simp
theorem range_proBetti :
    Set.range (b.proBetti R n : ProPath x y → _) =
      closure (Set.range (b.betti R n : πpath x y → _)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using ProPath.induction
    · exact isClosed_closure.preimage b.continuous_proBetti
    · exact subset_closure ⟨_, (b.proBetti_of _).symm⟩
  · exact closure_minimal (by rintro _ ⟨p,rfl⟩; exact ⟨_, b.proBetti_of p⟩)
      (isCompact_range b.continuous_proBetti).isClosed
variable [Finite α]
theorem range_proBetti_of_finite [Finite R] :
    Set.range (b.proBetti R n : ProPath x y → _) =
      Set.range (b.betti R n : πpath x y → _) := by
  rw [range_proBetti, (Set.toFinite _).isClosed.closure_eq]
theorem exists_betti_eq [Finite R] (p : ProPath x y) :
    ∃ q : πpath x y, b.betti R n q = b.proBetti R n p :=
  show b.proBetti R n p ∈ Set.range (b.betti R n : πpath x y → _) from
    b.range_proBetti_of_finite.subset (Set.mem_range_self p)
@[simp] theorem push_proBetti (b' : PathBasis Y β) (f : C(X,Y)) (p : ProPath x y) :
    b.push R n b' f x y (b.proBetti R n p) =
      b'.proBetti R n (p.map f) := by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (b'.continuous_proBetti.comp (ProPath.continuous_map f))
  · simp
@[simp] theorem changeBasis_proBetti [Finite β] (b' : PathBasis X β) (p : ProPath x y) :
    b.changeBasis R n b' x y (b.proBetti R n p) =
      b'.proBetti R n p := by
  simpa [push_id_eq] using b.push_proBetti (R := R) (n := n) b' (.id X) p
@[simp] theorem transport_proBetti [Finite β] (b' : PathBasis X β)
    (p : πpath x y) (q : ProPath w x) :
    b.transport R n b' w p (b.proBetti R n q) =
      b'.proBetti R n (q.trans (.of p)) := by simp [transport_apply]
theorem proBetti_ext (x y : X) {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TWords R α n →ₗ[R] M}
    (h : ∀ p : ProPath x y, f (b.proBetti R n p) = g (b.proBetti R n p)) : f = g :=
  b.betti_ext x y (fun p => by simpa using h (.of p))
theorem matrix_ext_pro (x y : X) {ι : Type*} {A B : Matrix ι (Word α n) R}
    (h : ∀ p : ProPath x y,
      A *ᵥ (b.proBetti R n p).coeff = B *ᵥ (b.proBetti R n p).coeff) : A = B :=
  b.matrix_ext x y (fun p => by simpa using h (.of p))
variable [DecidableEq α]
theorem transportGL_mulVec_proBetti (b' : PathBasis X α)
    (p : πpath x y) (q : ProPath w x) :
    (b.transportGL R n b' w p).val *ᵥ (b.proBetti R n q).coeff =
      (b'.proBetti R n (q.trans (.of p))).coeff := by
  rw [transportGL_val, toMatrix_mulVec, LinearEquiv.coe_coe, transport_proBetti]
theorem gl_ext_pro (x y : X) {A B : GL (Word α n) R}
    (h : ∀ p : ProPath x y,
      A.val *ᵥ (b.proBetti R n p).coeff = B.val *ᵥ (b.proBetti R n p).coeff) : A = B :=
  Units.ext (b.matrix_ext_pro x y h)
end PathBasis
public structure ProPathMap (f : X → Y) where
  map {x y : X} : ProPath x y → ProPath (f x) (f y)
  map_trans {x y z : X} (p : ProPath x y) (q : ProPath y z) :
    map (p.trans q) = (map p).trans (map q)
  continuous_map {x y : X} : Continuous (map (x := x) (y := y))
theorem _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ext.{_w0} : ∀ {X Y : Type _w0} {inst : TopologicalSpace.{_w0} X} {inst_1 : TopologicalSpace.{_w0} Y} {f : X → Y} {x y : OAI.NumberTheory.Transcendence.Curves.ProPathMap.{_w0} f}, Eq.{_w0 + 1} (@OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_w0} X Y inst inst_1 f x) (@OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_w0} X Y inst inst_1 f y) → Eq.{_w0 + 1} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ext_iff.{_w0} : ∀ {X Y : Type _w0} {inst : TopologicalSpace.{_w0} X} {inst_1 : TopologicalSpace.{_w0} Y} {f : X → Y} {x y : OAI.NumberTheory.Transcendence.Curves.ProPathMap.{_w0} f}, Eq.{_w0 + 1} x y ↔ Eq.{_w0 + 1} (@OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_w0} X Y inst inst_1 f x) (@OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_w0} X Y inst inst_1 f y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ext; exact _h⟩
@[simp] theorem _mtSimp_48.{_w0} : ∀ {X Y : Type _w0} [inst : TopologicalSpace.{_w0} X] [inst_1 : TopologicalSpace.{_w0} Y] {f : X → Y} (self : OAI.NumberTheory.Transcendence.Curves.ProPathMap.{_w0} f) {x y z : X} (p : OAI.NumberTheory.Transcendence.Curves.ProPath.{_w0} x y) (q : OAI.NumberTheory.Transcendence.Curves.ProPath.{_w0} y z), Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_w0} self (OAI.NumberTheory.Transcendence.Curves.ProPath.trans.{_w0} p q)) (OAI.NumberTheory.Transcendence.Curves.ProPath.trans.{_w0} (OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_w0} self p) (OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_w0} self q)) := @_root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_trans.{_w0}
variable {f : X → Y} {g : Y → Z}
namespace ProPathMap
variable (F : ProPathMap f)
@[simp] theorem map_refl (x : X) : F.map (.refl x) = .refl (f x) := by
  apply (ProPath.trans_left_cancel_iff (F.map (.refl x)) ..).mp
  rw [← map_trans]
  simp
@[simp] theorem map_symm (p : ProPath x y) : F.map p.symm = (F.map p).symm := by
  apply (ProPath.trans_left_cancel_iff (F.map p) ..).mp
  rw [← map_trans]
  simp
@[simp] theorem map_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    F.map (p.cast h k) = (F.map p).cast (congrArg f h) (congrArg f k) := by subst_vars; rfl
public def comp (G : ProPathMap g) (F : ProPathMap f) : ProPathMap (g ∘ f) where
  map p := G.map (F.map p)
  map_trans := by simp
  continuous_map := G.continuous_map.comp F.continuous_map
@[simp] theorem comp_map (G : ProPathMap g) (p : ProPath x y) :
    (G.comp F).map p = G.map (F.map p) := rfl
public def ofContinuousMap (f : C(X,Y)) : ProPathMap f where
  map := ProPath.map f
  map_trans := ProPath.map_trans f
  continuous_map := ProPath.continuous_map f
@[simp] theorem ofContinuousMap_map (f : C(X,Y)) (p : ProPath x y) :
    (ofContinuousMap f).map p = p.map f := rfl
end ProPathMap
namespace PathBasis
variable (b : PathBasis X α)
public def proPull (b' : PathBasis Y β) (R : Type u) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (F : ProPathMap f) : PathSeries X R β n where
  app p := b'.proBetti R n (F.map (.of p))
  aug_app := by simp
  app_trans := by simp
@[simp] theorem proPull_app (b' : PathBasis Y β) (F : ProPathMap f) (p : πpath x y) :
    (b'.proPull R n F).app p = b'.proBetti R n (F.map (.of p)) := rfl
variable [Finite α]
public def proPush (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y β) (F : ProPathMap f) (x y : X) :
    TWords R α n →ₗ[R] TWords R β n :=
  b.lift (b'.proPull R n F) x y
section
variable (b' : PathBasis Y β) (F : ProPathMap f)
@[simp] theorem proPush_proBetti (p : ProPath x y) :
    b.proPush R n b' F x y (b.proBetti R n p) =
      b'.proBetti R n (F.map p) := by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (b'.continuous_proBetti.comp F.continuous_map)
  · rw [proBetti_of, proPush, lift_betti, proPull_app]
@[simp] theorem proPush_betti (p : πpath x y) :
    b.proPush R n b' F x y (b.betti R n p) =
      b'.proBetti R n (F.map (.of p)) := by simp [proPush]
theorem proPush_comp [Finite β] (b'' : PathBasis Z γ) (G : ProPathMap g) (x y : X) :
    b.proPush R n b'' (G.comp F) x y =
      (b'.proPush R n b'' G (f x) (f y)).comp (b.proPush R n b' F x y) :=
  b.proBetti_ext x y (by simp)
@[simp] theorem proPush_ofContinuousMap (f : C(X,Y)) (x y : X) :
    b.proPush R n b' (.ofContinuousMap f) x y = b.push R n b' f x y :=
  b.proBetti_ext x y (by simp)
theorem proPush_mul (x y z : X) (u v : TWords R α n) :
    b.proPush R n b' F x z (u * v) =
      b.proPush R n b' F y z u * b.proPush R n b' F x y v :=
  b.lift_mul ..
@[simp] theorem proPush_one (x : X) : b.proPush R n b' F x x 1 = 1 := by
  simp [proPush]
@[simp] theorem aug_proPush (x y : X) (u : TWords R α n) :
    aug (b.proPush R n b' F x y u) = aug u :=
  b.aug_lift ..
theorem orderGE_proPush (x y : X) {u : TWords R α n} {m : ℕ} (h : u.OrderGE m) :
    (b.proPush R n b' F x y u).OrderGE m :=
  b.orderGE_lift _ _ _ h
theorem map_proPush {φ : R →+* S} (h : Continuous φ) (x y : X) (u : TWords R α n) :
    Series.map φ (b.proPush R n b' F x y u) = b.proPush S n b' F x y (Series.map φ u) :=
  b.map_lift _ _ φ x y (fun _ => b'.map_proBetti h _) _
theorem trunc_proPush {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (x y : X) (u : TWords R α n) :
    trunc h (b.proPush R n b' F x y u) = b.proPush R m b' F x y (trunc h u) :=
  b.trunc_lift _ _ h x y (fun _ => b'.trunc_proBetti _ _) _
variable [Finite β]
theorem proPush_surjective (hs : Surjective (F.map (x := x) (y := y))) :
    Surjective (b.proPush R n b' F x y) := by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q,hq⟩ := hs (.of p)
    exact ⟨b.proBetti R n q, by rw [proPush_proBetti, hq, proBetti_of]⟩
end
theorem proPush_bijective (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    Bijective (b.proPush R n b' F x y) :=
  OrzechProperty.bijective_of_surjective_of_injective .id _ injective_id
    (b.proPush_surjective b' F hs)
variable [DecidableEq α]
public def proPushGL (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    GL (Word α n) R :=
  ((isUnit_toMatrix _).mpr (b.proPush_bijective b' F hs)).unit
section
variable (b' : PathBasis Y α) (F : ProPathMap f)
  (hs : Surjective (F.map (x := x) (y := y)))
theorem proPushGL_val :
    (b.proPushGL R n b' F hs).val = toMatrix (b.proPush R n b' F x y) := rfl
theorem proPushGL_mulVec (u : TWords R α n) :
    (b.proPushGL R n b' F hs).val *ᵥ u.coeff = (b.proPush R n b' F x y u).coeff :=
  toMatrix_mulVec _ _
theorem proPushGL_proBetti (p : ProPath x y) :
    (b.proPushGL R n b' F hs).val *ᵥ (b.proBetti R n p).coeff =
      (b'.proBetti R n (F.map p)).coeff := by
  rw [proPushGL_mulVec, proPush_proBetti]
theorem map_proPushGL {φ : R →+* S} (h : Continuous φ) :
    GeneralLinearGroup.map φ (b.proPushGL R n b' F hs) =
      b.proPushGL S n b' F hs :=
  Units.ext ((toMatrix_map_iff (b.proPush R n b' F x y)
    (b.proPush S n b' F x y) φ).mpr (b.map_proPush _ _ h x y))
end
theorem embedding_units {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] [CompactSpace M] :
    Topology.IsEmbedding (Units.val : Mˣ → _) :=
  (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding
variable {D : Type*} [TopologicalSpace D]
theorem continuous_gl_iff (x y : X) {A : D → GL (Word α n) R} :
    Continuous A ↔ ∀ p : ProPath x y,
      Continuous (fun d => (A d).val *ᵥ (b.proBetti R n p).coeff) := by
  have : CompactSpace (Matrix (Word α n) (Word α n) R) :=
    inferInstanceAs (CompactSpace (Word α n → Word α n → R))
  constructor
  · exact fun h _ => (Units.continuous_val.comp h).matrix_mulVec continuous_const
  intro h
  rw [embedding_units.continuous_iff]
  have hc (v : TWords R α n) : Continuous (fun d => (A d).val *ᵥ v.coeff) := by
    induction v using b.betti_induction x y with
    | add v w i j =>
      change Continuous (fun d => (A d).val *ᵥ (v.coeff + w.coeff))
      simp only [mulVec_add]
      exact i.add j
    | smul r v i =>
      change Continuous (fun d => (A d).val *ᵥ (r • v.coeff))
      simp only [mulVec_smul]
      exact (continuous_const (y := r)).smul i
    | path p => simpa using h (.of p)
  apply continuous_matrix
  intro i j
  simpa [Function.comp_def] using
    (continuous_apply i).comp (hc (.ofFn (Pi.single j 1)))
end PathBasis
end
variable {R S α β : Type u} [CommRing R] [CommRing S] {n : ℕ}
namespace Series
public def magnusImage (R α : Type*) [CommRing R] (n : ℕ) : Submonoid (TWords R α n) :=
  MonoidHom.mrange (magnus R (.fin n))
@[simp] theorem magnus_mem (g : FreeGroup α) :
    magnus R (.fin n) g ∈ magnusImage R α n := ⟨g, rfl⟩
theorem magnusImage_le : magnusImage R α n ≤ principal R α (.fin n) := by
  rintro _ ⟨g,rfl⟩
  exact aug_magnus _
@[simp] theorem aug_magnusImage (a : magnusImage R α n) : aug a.val = 1 :=
  magnusImage_le a.property
theorem isUnit_magnusImage (a : magnusImage R α n) : IsUnit a.val :=
  isUnit_of_aug_one (aug_magnusImage a)
theorem inverse_mem_magnusImage {a : TWords R α n} (ha : a ∈ magnusImage R α n) :
    Ring.inverse a ∈ magnusImage R α n := by
  obtain ⟨g,rfl⟩ := ha
  exact ⟨g⁻¹, congrArg Subtype.val (map_inv (magnusPrincipal R (.fin n)) g)⟩
public instance : Group (magnusImage R α n) where
  inv a := ⟨Ring.inverse a.val, inverse_mem_magnusImage a.property⟩
  inv_mul_cancel a := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_magnusImage a))
@[simp] theorem coe_magnusImage_inv (a : magnusImage R α n) :
    (a⁻¹).val = Ring.inverse a.val := rfl
public def principalProdEquiv : principal R α (.fin n) × R ≃ TWords R α n where
  toFun p := p.1.val - 1 + algebraMap _ _ p.2
  invFun v := (⟨v - algebraMap _ _ (aug v) + 1, by simp⟩, aug v)
  left_inv := by rintro ⟨a,r⟩; simp
  right_inv := by intro v; simp
theorem card_principal_mul [Finite α] :
    Nat.card (principal R α (.fin n)) * Nat.card R =
      Nat.card R ^ Fintype.card (Word α n) := by
  rw [← Nat.card_prod, Nat.card_congr principalProdEquiv, Nat.card_congr coeffEquiv,
      Nat.card_fun, ← Nat.card_eq_fintype_card]
theorem card_principal [Finite α] [Finite R] :
    Nat.card (principal R α (.fin n)) =
      Nat.card R ^ (Fintype.card (Word α n) - 1) := by
  apply mul_right_cancel₀ (show Nat.card R ≠ 0 from Nat.card_pos.ne')
  rw [card_principal_mul, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
theorem card_magnusImage_dvd [Finite α] :
    Nat.card (magnusImage R α n) ∣ Nat.card R ^ Fintype.card (Word α n) := by
  rw [← card_principal_mul]
  exact dvd_mul_of_dvd_left
    (Subgroup.card_dvd_of_injective _ (Submonoid.inclusion_injective magnusImage_le)) _
theorem card_magnusImage_le [Finite α] [Finite R] :
    Nat.card (magnusImage R α n) ≤ Nat.card R ^ Fintype.card (Word α n) :=
  Nat.le_of_dvd (pow_pos Nat.card_pos _) card_magnusImage_dvd
theorem map_mem_magnusImage (φ : R →+* S) {a : TWords R α n}
    (ha : a ∈ magnusImage R α n) : map φ a ∈ magnusImage S α n := by
  obtain ⟨g,rfl⟩ := ha
  simp
public def mapImage (φ : R →+* S) : magnusImage R α n →* magnusImage S α n where
  toFun a := ⟨map φ a.val, map_mem_magnusImage φ a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)
@[simp] theorem coe_mapImage (φ : R →+* S) (a : magnusImage R α n) :
    (mapImage φ a).val = map φ a.val := rfl
theorem mapImage_surjective (φ : R →+* S) :
    Surjective (mapImage (α := α) (n := n) φ) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨⟨_,magnus_mem g⟩, Subtype.ext (map_magnus φ g)⟩
end Series
namespace PathBasis
variable (b : PathBasis X α)
@[simp] theorem betti_mem (p : πpath x y) :
    b.betti R n p ∈ magnusImage R α n :=
  magnus_mem _
theorem range_betti :
    Set.range (b.betti R n : πpath x y → _) = (magnusImage R α n : Set _) :=
  b.equiv.surjective.range_comp _
public def bettiLabel (R : Type u) [CommRing R] (n : ℕ) (p : πpath x y) :
    magnusImage R α n := ⟨_, b.betti_mem p⟩
@[simp] theorem coe_bettiLabel (p : πpath x y) :
    (b.bettiLabel R n p).val = b.betti R n p := rfl
theorem bettiLabel_surjective : Surjective (b.bettiLabel R n : πpath x y → _) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨b.equiv.symm g, Subtype.ext (by simp [betti])⟩
@[simp] theorem bettiLabel_trans (p : πpath x y) (q : πpath y z) :
    b.bettiLabel R n (p.trans q) = b.bettiLabel R n q * b.bettiLabel R n p :=
  Subtype.ext (b.betti_trans p q)
@[simp] theorem bettiLabel_refl (x : X) : b.bettiLabel R n (.refl x) = 1 :=
  Subtype.ext (b.betti_refl x)
@[simp] theorem bettiLabel_symm (p : πpath x y) :
    b.bettiLabel R n p.symm = (b.bettiLabel R n p)⁻¹ :=
  Subtype.ext (b.betti_symm _)
@[simp] theorem mapImage_bettiLabel (φ : R →+* S) (p : πpath x y) :
    mapImage φ (b.bettiLabel R n p) = b.bettiLabel S n p :=
  Subtype.ext (b.map_betti φ _)
public def bettiAction (R : Type u) [CommRing R] (n : ℕ) :
    PathAction (fun _ : X => magnusImage R α n) where
  act p := Equiv.mulLeft (b.bettiLabel R n p)
  act_trans p q a := by simp
@[simp] theorem bettiAction_act (p : πpath x y) (a : magnusImage R α n) :
    (b.bettiAction R n).act p a = b.bettiLabel R n p * a := rfl
variable [Finite α] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
@[simp] theorem proBetti_mem (p : ProPath x y) :
    b.proBetti R n p ∈ magnusImage R α n := by
  obtain ⟨q,h⟩ := b.exists_betti_eq (R := R) (n := n) p
  rw [← h]
  exact b.betti_mem q
public def proLabel (R : Type u) [CommRing R] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
    (n : ℕ) (p : ProPath x y) : magnusImage R α n :=
  ⟨_, b.proBetti_mem p⟩
@[simp] theorem coe_proLabel (p : ProPath x y) :
    (b.proLabel R n p).val = b.proBetti R n p := rfl
theorem continuous_proLabel :
    Continuous (b.proLabel R n : ProPath x y → _) :=
  b.continuous_proBetti.subtype_mk _
@[simp] theorem proLabel_of (p : πpath x y) :
    b.proLabel R n (.of p) = b.bettiLabel R n p :=
  Subtype.ext (b.proBetti_of p)
@[simp] theorem proLabel_trans (p : ProPath x y) (q : ProPath y z) :
    b.proLabel R n (p.trans q) = b.proLabel R n q * b.proLabel R n p :=
  Subtype.ext (b.proBetti_trans p q)
@[simp] theorem proLabel_refl (x : X) : b.proLabel R n (.refl x) = 1 :=
  Subtype.ext (b.proBetti_refl x)
@[simp] theorem proLabel_symm (p : ProPath x y) :
    b.proLabel R n p.symm = (b.proLabel R n p)⁻¹ :=
  Subtype.ext (b.proBetti_symm p)
@[simp] theorem mapImage_proLabel [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (φ : R →+* S) (p : ProPath x y) :
    mapImage φ (b.proLabel R n p) = b.proLabel S n p :=
  Subtype.ext (b.map_proBetti continuous_of_discreteTopology p)
theorem proLabel_surjective : Surjective (b.proLabel R n : ProPath x y → _) := by
  intro a
  obtain ⟨p,rfl⟩ := b.bettiLabel_surjective (x := x) (y := y) a
  exact ⟨_, b.proLabel_of p⟩
@[simp] theorem bettiAction_proAct (p : ProPath x y) (a : magnusImage R α n) :
    (b.bettiAction R n).proAct p a = b.proLabel R n p * a := by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.bettiAction R n).lc a).continuous (b.continuous_proLabel.mul continuous_const)
  · simp
theorem proPush_mem [Finite β] (b' : PathBasis Y β)
    {f : X → Y} (F : ProPathMap f) (x y : X) {a : TWords R α n}
    (h : a ∈ magnusImage R α n) :
    b.proPush R n b' F x y a ∈ magnusImage R β n := by
  obtain ⟨p,rfl⟩ : ∃ p : πpath x y, b.betti R n p = a := b.range_betti.symm.subset h
  simp
end PathBasis
namespace Series
variable [Finite α] [DecidableEq α]
public def principalGL : principal R α (.fin n) →* GL (Word α n) R :=
  MonoidHom.toHomUnits
    (leftMatrix.toMonoidHom.comp (principal R α (.fin n)).subtype)
theorem principalGL_val (u : principal R α (.fin n)) :
    (principalGL u).val = leftMatrix u.val := rfl
theorem leftMatrix_injective :
    Injective (leftMatrix (R := R) (α := α) (n := n)) := by
  intro f g h
  have e := congrArg (fun A => A *ᵥ (1 : TWords R α n).coeff) h
  rw [leftMatrix_mulVec, leftMatrix_mulVec, mul_one, mul_one] at e
  exact coeff_injective e
theorem principalGL_injective :
    Injective (principalGL (R := R) (α := α) (n := n)) :=
  fun _ _ h => Subtype.ext (leftMatrix_injective (congrArg Units.val h))
public def labelGL : magnusImage R α n →* GL (Word α n) R :=
  principalGL.comp (Submonoid.inclusion magnusImage_le)
theorem labelGL_val (a : magnusImage R α n) :
    (labelGL a).val = leftMatrix a.val := rfl
theorem labelGL_injective :
    Injective (labelGL (R := R) (α := α) (n := n)) :=
  principalGL_injective.comp (Submonoid.inclusion_injective _)
@[simp] theorem map_labelGL (φ : R →+* S) (a : magnusImage R α n) :
    GeneralLinearGroup.map φ (labelGL a) = labelGL (mapImage φ a) :=
  Units.ext (map_leftMatrix _ _)
end Series
namespace PathBasis
variable [Finite α] [DecidableEq α] (b : PathBasis X α)
theorem transportGL_same_eq (a : X) (p : πpath x y) :
    b.transportGL R n b a p = labelGL (b.bettiLabel R n p) :=
  Units.ext (b.transportGL_same a p)
public def glAction (R : Type u) [CommRing R] (n : ℕ) :
    PathAction (fun _ : X => GL (Word α n) R) where
  act p := Equiv.mulLeft (labelGL (b.bettiLabel R n p))
  act_trans p q g := by
    change labelGL _ * g = _
    rw [bettiLabel_trans, map_mul, mul_assoc]
    rfl
@[simp] theorem glAction_act (p : πpath x y) (g : GL (Word α n) R) :
    (b.glAction R n).act p g = labelGL (b.bettiLabel R n p) * g := rfl
variable [Finite R] [TopologicalSpace R] [DiscreteTopology R]
@[simp] theorem glAction_proAct (p : ProPath x y) (g : GL (Word α n) R) :
    (b.glAction R n).proAct p g = labelGL (b.proLabel R n p) * g := by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.glAction R n).lc g).continuous
      ((show Continuous (fun a => labelGL a * g) from
        continuous_of_discreteTopology).comp b.continuous_proLabel)
  · simp
variable {f : X → Y} (b' : PathBasis Y α) (F : ProPathMap f)
theorem proPushGL_transport (p : ProPath x y)
    (h : Surjective (F.map (x := w) (y := x)))
    (k : Surjective (F.map (x := w) (y := y))) :
    b.proPushGL R n b' F k * labelGL (b.proLabel R n p) =
      labelGL (b'.proLabel R n (F.map p)) * b.proPushGL R n b' F h := by
  apply b.gl_ext_pro w x
  intro q
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    proPushGL_proBetti, labelGL_val, labelGL_val, leftMatrix_mulVec, leftMatrix_mulVec,
    coe_proLabel, coe_proLabel, ← proBetti_trans, proPushGL_proBetti, F.map_trans,
    proBetti_trans]
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.GalMatrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Set Function Filter Topology
open Series Matrix
section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {α β : Type} [Finite α] [DecidableEq α]
public def ProPathMap.gal [ProGalois] [SmoothCurve k A]
    (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) :
    ProPathMap (Sol.conj (A := A) σ e) where
  map {_ _} := ProPath.gal σ (.conj σ e _) (.conj σ e _)
  map_trans _ _ := ProPath.gal_trans ..
  continuous_map := (ProPath.gal ..).continuous
namespace PathBasis
variable (b : PathBasis (Sol ι A) α) (n : ℕ) (b' : PathBasis (Sol ι' A) α)
  (x y : Sol ι A) (x' y' : Sol ι' A)
public def IsGalMatrix (σ : Gal(ℂ/ℚ)) (M : GL (Word α n) ZHat) : Prop :=
  Sol.Conj σ x x' ∧ Sol.Conj σ y y' ∧
  ∀ (p : ProPath x y) (p' : ProPath x' y'), ProPath.GalRel σ p p' →
    M.val *ᵥ (b.proBetti ZHat n p).coeff = (b'.proBetti ZHat n p').coeff
public def galMatrix (σ : Gal(ℂ/ℚ)) : GL (Word α n) ZHat := by
  classical
  exact if h : ∃! M, b.IsGalMatrix n b' x y x' y' σ M then h.exists.choose else 1
variable {x y x' y'} [ProGalois] [SmoothCurve k A]
variable {b b' n} in
theorem IsGalMatrix.unique {M N}
    (h : b.IsGalMatrix n b' x y x' y' σ M)
    (k : b.IsGalMatrix n b' x y x' y' σ N) : M = N :=
  b.gl_ext_pro x y fun p =>
    let r := ProPath.galRel σ h.1 h.2.1 p
    (h.2.2 _ _ r).trans (k.2.2 _ _ r).symm
variable {b b' n} in
theorem IsGalMatrix.eq {M}
    (h : b.IsGalMatrix n b' x y x' y' σ M) :
    b.galMatrix n b' x y x' y' σ = M := by
  have e : ∃! N, b.IsGalMatrix n b' x y x' y' σ N := ⟨_,h,fun _ k => k.unique h⟩
  rw [galMatrix,dif_pos e]
  exact e.exists.choose_spec.unique h
theorem gal_map_surjective (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) (x y : Sol ι A) :
    Surjective ((ProPathMap.gal σ e).map (x := x) (y := y)) :=
  (ProPath.gal ..).surjective
theorem isGalMatrix_proPush (σ : Gal(ℂ/ℚ)) (hx : Sol.Conj σ x x')
    (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ
      (b.proPushGL ZHat n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y)) := by
  have e := hx.base
  have ex : x' = Sol.conj σ e x := hx.conj_eq.symm
  have ey : y' = Sol.conj σ e y := hy.conj_eq.symm
  subst x' y'
  refine ⟨hx,hy,fun p p' h => ?_⟩
  rw [proPushGL_proBetti, ← h.gal_eq]
  rfl
theorem isGalMatrix (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ (b.galMatrix n b' x y x' y' σ) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]
  exact b.isGalMatrix_proPush n b' σ hx hy
theorem galMatrix_proBetti {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' x y x' y' σ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b'.proBetti ZHat n p').coeff :=
  (b.isGalMatrix n b' h.source h.target).2.2 p p' h
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
theorem map_galMatrix_proBetti {φ : ZHat →+* R} (hc : Continuous φ)
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti R n p).coeff =
      (b'.proBetti R n p').coeff := by
  rw [← b.map_proBetti hc, ← b'.map_proBetti hc]
  have e (u : TWords ZHat α n) : (Series.map φ u).coeff = φ ∘ u.coeff := by
    funext i; simp
  rw [e,e]
  funext i
  exact (φ.map_mulVec _ (b.proBetti ZHat n p).coeff i).symm.trans
    (congrArg φ (congrFun (b.galMatrix_proBetti n b' h) i))
theorem mod_galMatrix_proBetti (m : ℕ) [NeZero m]
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti (ZMod m) n p).coeff =
      (b'.proBetti (ZMod m) n p').coeff :=
  b.map_galMatrix_proBetti n b' (ZHat.continuous_mod m) h
@[simp] theorem galMatrix_one (x y : Sol ι A) :
    b.galMatrix n b x y x y 1 = 1 :=
  b.gl_ext_pro x y (fun p => (b.galMatrix_proBetti n b (.one p)).trans (by simp))
theorem galMatrix_mul (b'' : PathBasis (Sol ι'' A) α)
    {x'' y'' : Sol ι'' A} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') :
    b.galMatrix n b'' x y x'' y'' (τ * σ) =
      b'.galMatrix n b'' x' y' x'' y'' τ * b.galMatrix n b' x y x' y' σ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  rw [Units.val_mul, ← mulVec_mulVec, b.galMatrix_proBetti n b' h,
    b'.galMatrix_proBetti n b'' (ProPath.galRel τ hx' hy' _)]
  exact b.galMatrix_proBetti n b'' (h.mul (ProPath.galRel ..))
theorem galMatrix_inv (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b'.galMatrix n b x' y' x y (σ⁻¹) = (b.galMatrix n b' x y x' y' σ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← b.galMatrix_mul n b' b hx hy hx.inv hy.inv]
  simp
theorem galMatrix_ext (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : Sol.Conj σ x x') (hy' : Sol.Conj σ y y')
    (e : galRes σ = galRes τ) :
    b.galMatrix n b' x y x' y' σ = b.galMatrix n b' x y x' y' τ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx' hy' p
  rw [b.galMatrix_proBetti n b' h, b.galMatrix_proBetti n b' (h.of_galRes_eq hx hy e.symm)]
theorem continuous_galMatrix {D : Type*} [TopologicalSpace D] {g : D → Gal(ℂ/ℚ)}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) :
    Continuous (fun t => b.galMatrix n b' x y x' y' (g t)) := by
  rw [b.continuous_gl_iff x y]
  intro p
  have h t := b.galMatrix_proBetti n b' (ProPath.galRel (g t) (hx' t) (hy' t) p)
  simp_rw [h]
  have hp := ProPath.continuous_gal hx hy hx' hy' hc (continuous_const (y := p))
  exact Series.continuous_coeff.comp (b'.continuous_proBetti.comp hp)
theorem map_galMatrix_eq {φ : ZHat →+* R} (hc : Continuous φ)
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ) =
      b.proPushGL R n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq, map_proPushGL _ _ _ _ hc]
theorem galMatrix_natural {l D : Type} [Field l] [CommRing D] [Algebra l D]
    [SmoothCurve l D] {j j' : l →+* ℂ} [Finite β] [DecidableEq β]
    (d : PathBasis (Sol j D) β) (d' : PathBasis (Sol j' D) β)
    (φ : D →+* A)
    {f : C(Sol ι A, Sol j D)} {f' : C(Sol ι' A, Sol j' D)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a))
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (d.galMatrix n d' (f x) (f y) (f' x') (f' y') σ).val * toMatrix (b.push ZHat n d f x y)
      = toMatrix (b'.push ZHat n d' f' x' y') * (b.galMatrix n b' x y x' y' σ).val := by
  apply b.matrix_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  simp only [← mulVec_mulVec, toMatrix_mulVec, push_proBetti,
    d.galMatrix_proBetti n d' (h.map φ hf hf'), b.galMatrix_proBetti n b' h]
theorem galMatrix_transport {z : Sol ι A} {z' : Sol ι' A}
    (hz : Sol.Conj σ z z') {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' z y z' y' σ).val * leftMatrix (b.proBetti ZHat n p) =
      leftMatrix (b'.proBetti ZHat n p') * (b.galMatrix n b' z x z' x' σ).val := by
  apply b.matrix_ext_pro z x
  intro q
  have g := ProPath.galRel σ hz h.source q
  rw [← mulVec_mulVec, leftMatrix_mulVec, ← proBetti_trans, ← mulVec_mulVec,
    b.galMatrix_proBetti n b' g, leftMatrix_mulVec,
    b.galMatrix_proBetti n b' (g.trans h), proBetti_trans]
theorem mod_galMatrix_transport (m : ℕ) [NeZero m]
    {z : Sol ι A} {z' : Sol ι' A}
    (hz : Sol.Conj σ z z') {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z y z' y' σ)
      * labelGL (b.proLabel (ZMod m) n p) =
      labelGL (b'.proLabel (ZMod m) n p')
      * GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z x z' x' σ) := by
  have e := congrArg (fun P : Matrix _ _ ZHat => P.map (ZHat.mod m))
    (b.galMatrix_transport n b' hz h)
  simp only [Matrix.map_mul, map_leftMatrix,
    map_proBetti _ (ZHat.continuous_mod m)] at e
  exact Units.ext e
theorem galMatrix_change (c : PathBasis (Sol ι A) α) (x y : Sol ι A) :
    b.galMatrix n c x y x y 1 = b.transportGL ZHat n c x (.refl y) := by
  apply b.gl_ext_pro x y
  intro p
  rw [b.galMatrix_proBetti n c (.one p), transportGL_mulVec_proBetti]
  simp
theorem galMatrix_val (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (b.galMatrix n b' x y x' y' σ).val =
      toMatrix (b.proPush ZHat n b' (ProPathMap.gal σ hx.base) x y) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]; rfl
theorem galMatrix_triangular (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (v w : Word α n) (h : v.val.length < w.val.length) :
    (b.galMatrix n b' x y x' y' σ).val v w = 0 := by
  rw [b.galMatrix_val n b' hx hy, proPush, toMatrix_lift_triangular _ _ _ _ _ _ h]
end PathBasis
end
namespace PathBasis
variable {K : IntermediateField ℚ ℂ}
    {A : Type} [CommRing A] [Algebra K A]
    {α : Type} [Finite α] [DecidableEq α]
variable (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A)
public def gal (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A) :
    GK K →* GL (Word α n) ZHat := by
  classical
  exact if h : ∃ g : GK K →* GL (Word α n) ZHat,
    ∀ (τ : GK K) (σ : Gal(ℂ/ℚ)), galRes σ = τ →
      g τ = b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) σ then
    h.choose else 1
variable [ProGalois] [NumberField K] [SmoothCurve K A]
theorem gal_apply (τ : GK K) {σ : Gal(ℂ/ℚ)} (h : galRes σ = τ) :
    b.gal n x y τ =
      b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) σ := by
  unfold gal
  split
  · rename_i hh; exact hh.choose_spec τ σ h
  · rename_i hh; exfalso; apply hh
    let M := b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))
    have hr (g : GK K) : galRes (liftGQ g) ∈ GK K := by rw [galRes_liftGQ]; exact g.property
    have e (g : GK K) (σ : Gal(ℂ/ℚ)) (h : galRes σ = g) : M (liftGQ g) = M σ :=
      b.galMatrix_ext n b (x.algebraic_extend _) (y.algebraic_extend _)
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g))
        (by rw [galRes_liftGQ,h])
    refine ⟨MonoidHom.mk' (fun g => M (liftGQ g)) (fun g f => ?_), e⟩
    exact (e (g*f) (liftGQ g * liftGQ f) (by simp)).trans
      (b.galMatrix_mul n b b
        (x.conj_extend_fixed (hr f)) (y.conj_extend_fixed (hr f))
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g)))
theorem gal_proBetti (τ : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    (b.gal n x y τ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b.proBetti ZHat n (ProPath.galK x y τ p)).coeff := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_proBetti n b (ProPath.galK_rel x y τ p (galRes_liftGQ _))
theorem map_gal_proBetti {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] {φ : ZHat →+* R} (hc : Continuous φ)
    (τ : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    (GeneralLinearGroup.map φ (b.gal n x y τ)).val *ᵥ (b.proBetti R n p).coeff =
      (b.proBetti R n (ProPath.galK x y τ p)).coeff := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.map_galMatrix_proBetti n b hc (ProPath.galK_rel x y τ p (galRes_liftGQ _))
theorem continuous_gal : Continuous (b.gal n x y) := by
  rw [b.continuous_gl_iff (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))]
  intro p
  simp_rw [gal_proBetti]
  exact Series.continuous_coeff.comp (b.continuous_proBetti.comp
    (ProPath.continuous_galK x y continuous_id' continuous_const))
theorem gal_triangular (τ : GK K) (v w : Word α n) (h : v.val.length < w.val.length) :
    (b.gal n x y τ).val v w = 0 := by
  have e : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_triangular n b (x.conj_extend_fixed e) (y.conj_extend_fixed e) v w h
theorem gal_natural {L : IntermediateField ℚ ℂ} [NumberField L]
    {D : Type} [CommRing D] [Algebra L D] [SmoothCurve L D]
    {β : Type} [Finite β] [DecidableEq β]
    (d : PathBasis (Sol (algebraMap L ℂ) D) β) (u v : Sol (RingHom.id L) D)
    (φ : D →+* A)
    {f : C(Sol (algebraMap K ℂ) A, Sol (algebraMap L ℂ) D)}
    (hf : ∀ x a, f x a = x (φ a))
    (hx : f (x.extend (algebraMap K ℂ)) = u.extend (algebraMap L ℂ))
    (hy : f (y.extend (algebraMap K ℂ)) = v.extend (algebraMap L ℂ))
    (τ : GK K) (τ' : GK L) (hτ : (τ : GQ) = τ') :
    (d.gal n u v τ').val * toMatrix (b.push ZHat n d f (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) =
      toMatrix (b.push ZHat n d f (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) * (b.gal n x y τ).val := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _),
    d.gal_apply n u v τ' ((galRes_liftGQ τ).trans hτ), ← hx, ← hy]
  have e : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
  exact b.galMatrix_natural n b d d φ hf hf (x.conj_extend_fixed e) (y.conj_extend_fixed e)
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.StdEmb ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Cardinal
variable (p : ℕ) [Fact p.Prime]
theorem mk_padic_le_continuum : #(ℚ_[p]) ≤ 𝔠 := by
  let f : ℚ_[p] → ℚ → ℝ := fun x q => dist x q
  have hf : Function.Injective f := by
    intro x y h
    have H : dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow, mk_real, Cardinal.mkRat, lift_id, lift_id, continuum_power_aleph0]
private theorem embed_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (h : #R = 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing R
  have hF : #F = 𝔠 := (mk_fractionRing R).trans h
  let L := AlgebraicClosure F
  have hi := (algebraMap F L).injective
  have hL : #L = 𝔠 := by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩
private theorem exists_emb :
    ∃ σ : ℚ_[p] →+* ℂ,
      ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ := by
  have h : #(MvPolynomial ℂ ℚ_[p]) = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f, hf⟩ := embed_domain h
  exact ⟨_, f, hf, rfl⟩
section
public def stdEmb : ℚ_[p] →+* ℂ := (exists_emb p).choose
theorem exists_injective_mvPolynomial_stdEmb :
    ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ, Function.Injective f ∧ f.comp MvPolynomial.C = stdEmb p :=
  (exists_emb p).choose_spec
public def stdEmbInt : ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)
theorem stdEmbInt_apply (x : ℤ_[p]) : stdEmbInt p x = stdEmb p ↑x := rfl
theorem stdEmbInt_injective : Function.Injective (stdEmbInt p) :=
  (stdEmb p).injective.comp Subtype.val_injective
end
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.RSys ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local
variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable (V : Vertex K ι)
public def galC (p : Nat.Primes) : GK K →* GL ι ℂ :=
  (GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p))).comp V.gal
lemma galC_apply (p : Nat.Primes) (σ : GK K) :
    V.galC p σ =
      GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p)) (V.gal σ) := rfl
public def sys (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) ι where
  P := V.P
  T i := V.galC i.1 i.2
@[simp]
lemma sys_P (S : Set Nat.Primes) :
    (V.sys S).P = V.P := rfl
@[simp]
lemma sys_T (S : Set Nat.Primes) (i : ↥S × ↥(GK K)) :
    (V.sys S).T i = V.galC i.1 i.2 := rfl
lemma baseChange_sys {S T : Set Nat.Primes} (h : K ≤ L) (hS : T ⊆ S) :
    (V.baseChange h).sys T =
      (V.sys S).restrict qbar
        (Prod.map (Set.inclusion hS) (Subgroup.inclusion (GK_antitone h))) := rfl
@[simp]
lemma baseChange_galC (h : K ≤ L) (p : Nat.Primes) (σ : GK L) :
    (V.baseChange h).galC p σ = V.galC p (Subgroup.inclusion (GK_antitone h) σ) :=
  rfl
@[simp]
lemma unit_galC (p : Nat.Primes) (σ : GK K) : (unit K ι).galC p σ = 1 :=
  by rw [galC_apply, unit_gal, map_one]
lemma unit_sys (S : Set Nat.Primes) :
    (unit K ι).sys S = RSys.trivialSys qbar (↥S × ↥(GK K)) ι :=
  RSys.ext rfl (funext fun _ => unit_galC _ _)
@[simp]
lemma reindex_galC (e : ι ≃ J) (p : Nat.Primes) (σ : GK K) :
    (V.reindex e).galC p σ = glReindex e (V.galC p σ) := rfl
lemma reindex_sys (e : ι ≃ J) (S : Set Nat.Primes) :
    (V.reindex e).sys S = (V.sys S).reindex e := rfl
@[simp]
lemma sum_galC (W : Vertex K J) (p : Nat.Primes) (σ : GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ, W.galC p σ) :=
  map_glSum _ _ _
lemma sum_sys (W : Vertex K J) (S : Set Nat.Primes) :
    (V.sum W).sys S = (V.sys S).sum (W.sys S) :=
  RSys.ext rfl (funext fun _ => sum_galC _ _ _ _)
@[simp]
lemma copies_galC (p : Nat.Primes) (σ : GK K) :
    (V.copies J).galC p σ = glCopies J (V.galC p σ) :=
  map_glCopies _ _ _
@[simp]
lemma sigma_galC {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
    (W : ∀ i, Vertex K (δ i)) (p : Nat.Primes) (σ : GK K) :
    (sigma W).galC p σ = glBlock (fun i => (W i).galC p σ) :=
  map_glBlock _ _
end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end

namespace OAI.MT
public def M6 : Prop := ∀ {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {x : (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp R)).pt} {I : Type} [Finite I] (act : OAI.NumberTheory.Transcendence.EtPath x x →* Equiv.Perm I), IsLocallyConstant act → ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (_ : Module.Finite R A) (e : I ≃ OAI.NumberTheory.Transcendence.Sol x.rv A), ∀ g : OAI.NumberTheory.Transcendence.EtPath x x, ∀ i, g.trSol (e i) = e (act g i)
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M5 → OAI.MT.M6
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → OAI.MT.M6 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 => h2 hm1 hm2 hm3 hm4 hm5 (h1 hm5)
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
