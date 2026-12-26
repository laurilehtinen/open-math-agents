import OMAStatements.S_mo_409550
import Mathlib

-- Reduction mo-409550.R2 of MathOverflow 409550 (Convergence of sum (2+sin n)^n / (3^n n^a))
-- Adapted from mo-83550.R3 (FlintCooksonHills.flint_hills_series_converges.R2, credit: @mucoucah)
-- and OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0.
-- Derivation from pi_exp follows MathOverflow answer 515940 (https://mathoverflow.net/a/515940).
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This reduction collapses the merged tree below R1 into one file. Everything that is already
-- proved there is inlined and checked here: the dyadic-spacing lemma (R1.H2), the admissible
-- parameter choice (R1.H1.R1.H1), the selection of separated approximations (R1.H1.R1.H2), the
-- glue turning a finite exclusion into the irrationality exponent bound for pi (R1.H1.R1), the
-- glue of R1.H1.R1.H3.R1, and the transfer from |sin n| to the distance of q pi to the integers (R1).
-- What remains are the two genuinely hard determinant statements about the truncated logarithmic
-- interpolation matrix built from rational approximations p_i/q_i of pi:
-- H1 (geometry): for admissible parameters and separated weights, the matrix has full row rank
--   (is linearly independent) at cofinally many degree bounds H;
-- H2 (arithmetic and analysis): if moreover every selected p_i/q_i is a q_i^(-nu) approximation of
--   pi, the rows become dependent at all sufficiently large degree bounds H.
-- Proof parts adapted from OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0, see below.

namespace OMA.R_mo_409550_R2

def H1 : Prop :=
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧
      let R := {b : Fin (m+1) → ℕ // v*b 0 + (∑ i : Fin m, wt i*b i.succ)/θ < H}
      let T := {a : Fin (m+1) → ℕ // w*a 0 + ∑ i : Fin m, wt i*a i.succ ≤ H}
      LinearIndependent ℂ (fun r : Fin K × R => fun t : T =>
        let b := r.2.val
        let a := t.val
        ((MvPolynomial.C (σ := Fin m) ((1+(Polynomial.X : Polynomial ℂ))^a 0) * ∏ i : Fin m,
          (MvPolynomial.C (σ := Fin m) (Polynomial.C ((r.1.val : ℂ)*(2*Complex.I*(p i : ℂ)/q i)) +
            PowerSeries.trunc ⌈F*wt i/v⌉₊ (PowerSeries.log ℂ)) +
            MvPolynomial.X (R := Polynomial ℂ) i)^a i.succ).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin m => b i.succ))).coeff (b 0))

def H2 : Prop :=
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      (∀ i < m, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν)) →
      ∃ L : ℝ, ∀ H : ℝ, L ≤ H → ¬
      let R := {b : Fin (m+1) → ℕ // v*b 0 + (∑ i : Fin m, wt i*b i.succ)/θ < H}
      let T := {a : Fin (m+1) → ℕ // w*a 0 + ∑ i : Fin m, wt i*a i.succ ≤ H}
      LinearIndependent ℂ (fun r : Fin K × R => fun t : T =>
        let b := r.2.val
        let a := t.val
        ((MvPolynomial.C (σ := Fin m) ((1+(Polynomial.X : Polynomial ℂ))^a 0) * ∏ i : Fin m,
          (MvPolynomial.C (σ := Fin m) (Polynomial.C ((r.1.val : ℂ)*(2*Complex.I*(p i : ℂ)/q i)) +
            PowerSeries.trunc ⌈F*wt i/v⌉₊ (PowerSeries.log ℂ)) +
            MvPolynomial.X (R := Polynomial ℂ) i)^a i.succ).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin m => b i.succ))).coeff (b 0))


/-!
Specializes the parameter construction in OpenAI's The irrationality
exponent of pi is 2, commit 3344da59991ed94f9ba711217b29c1d760badfa6.
The Parameters, Sigma, DimensionLimits, and Dimension modules and the
initial-scale lemma are combined for the single-file project checker.
-/

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

namespace OAI

namespace PiExponent

theorem exists_rational_parameters (ν : ℝ) (hν : 2 < ν) :
    ∃ θ A B C : ℚ,
      0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
      ν * ((A : ℝ) - θ) > 1 - θ ∧
      1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧
      (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 := by
  have hνpos : 0 < ν := by linarith
  have hdiv : 1 / ν < (1 / 2 : ℝ) :=
    (div_lt_iff₀ hνpos).2 (by linarith)
  obtain ⟨b, hbl, hbu⟩ := exists_rat_btwn (show (1 / 2 : ℝ) < 1 - 1 / ν by linarith)
  have hbpos : 0 < (b : ℝ) := by linarith
  have hb1 : (b : ℝ) < 1 := by
    have := one_div_pos.mpr hνpos
    linarith
  have hνb : ν * (b : ℝ) < ν - 1 := calc
    _ < ν * (1 - 1 / ν) := mul_lt_mul_of_pos_left hbu hνpos
    _ = ν - 1 := by field_simp
  have hcoeff : 0 < ν * (1 - (b : ℝ)) - 1 := by nlinarith
  have hδtop : 0 < min (1 : ℝ) ((2 * (b : ℝ) - 1) / ((b : ℝ) * b)) :=
    lt_min (by norm_num) (div_pos (by linarith) (mul_pos hbpos hbpos))
  obtain ⟨δ, hδpos, hδtop⟩ := exists_rat_btwn hδtop
  have hδ1 : (δ : ℝ) < 1 := lt_of_lt_of_le hδtop (min_le_left _ _)
  have hδsmall : (δ : ℝ) < (2 * (b : ℝ) - 1) / ((b : ℝ) * b) :=
    lt_of_lt_of_le hδtop (min_le_right _ _)
  have hδprod : (δ : ℝ) * ((b : ℝ) * b) < 2 * (b : ℝ) - 1 :=
    (lt_div_iff₀ (mul_pos hbpos hbpos)).mp hδsmall
  let θ : ℚ := 1 - δ
  let A : ℚ := 1 - b * δ
  have hθcast : (θ : ℝ) = 1 - (δ : ℝ) := by simp [θ]
  have hAcast : (A : ℝ) = 1 - (b : ℝ) * δ := by simp [A]
  have hθpos : 0 < (θ : ℝ) := by rw [hθcast]; linarith
  have hθA : (θ : ℝ) < A := by
    rw [hθcast, hAcast]
    nlinarith [mul_pos (sub_pos.mpr hb1) hδpos]
  have hApos : 0 < (A : ℝ) := lt_trans hθpos hθA
  have hA1 : (A : ℝ) < 1 := by
    rw [hAcast]
    nlinarith [mul_pos hbpos hδpos]
  have hAsq : (A : ℝ) ^ 2 < θ := by
    rw [hAcast, hθcast]
    nlinarith [mul_pos hδpos (sub_pos.mpr hδprod)]
  have hgap : 1 - (θ : ℝ) < ν * ((A : ℝ) - θ) := by
    rw [hAcast, hθcast]
    nlinarith [mul_pos hcoeff hδpos]
  have hCinterval : (A : ℝ) / θ < 1 / A := by
    apply (div_lt_div_iff₀ hθpos hApos).2
    nlinarith
  obtain ⟨C, hClo, hChi⟩ := exists_rat_btwn hCinterval
  have hC1 : 1 < (C : ℝ) := by
    have : (1 : ℝ) < (A : ℝ) / θ := (lt_div_iff₀ hθpos).2 (by simpa using hθA)
    exact lt_trans this hClo
  have hCpos : 0 < (C : ℝ) := by linarith
  have hACθ : (A : ℝ) < (C : ℝ) * θ := (div_lt_iff₀ hθpos).mp hClo
  have hCA : (C : ℝ) * A < 1 := (lt_div_iff₀ hApos).mp hChi
  have hAinvC : (A : ℝ) < 1 / C := (lt_div_iff₀ hCpos).2 (by nlinarith)
  have hCθ1 : (C : ℝ) * θ < 1 := by nlinarith [mul_lt_mul_of_pos_left hθA hCpos]
  have hBinterval : (A : ℝ) < min (1 / (C : ℝ)) ((C : ℝ) * θ) :=
    lt_min hAinvC hACθ
  obtain ⟨B, hBlo, hBhi⟩ := exists_rat_btwn hBinterval
  have hBinv : (B : ℝ) < 1 / C := lt_of_lt_of_le hBhi (min_le_left _ _)
  have hBCθ : (B : ℝ) < (C : ℝ) * θ := lt_of_lt_of_le hBhi (min_le_right _ _)
  exact ⟨θ, A, B, C, hθpos, hθA, hBlo, lt_trans hBCθ hCθ1,
    hgap, hC1, hBinv, hBCθ, hCθ1⟩

theorem exists_eta_preserving_exponent_gap
    (nu theta A : ℝ) (hnu : 2 < nu) (hA : 0 < A)
    (hgap : 1 - theta < nu * (A - theta)) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      0 < nu * (A * (1 - eta) - theta) - (1 - theta) := by
  let gap : ℝ := nu * (A - theta) - (1 - theta)
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have hnu_pos : 0 < nu := by linarith
  have hden_pos : 0 < 2 * nu * A := by positivity
  let eta : ℝ := min (1 / 2) (gap / (2 * nu * A))
  have heta_pos : 0 < eta := by
    dsimp [eta]
    exact lt_min (by norm_num) (div_pos hgap_pos hden_pos)
  have heta_half : eta ≤ 1 / 2 := min_le_left _ _
  have heta_lt_one : eta < 1 := by linarith
  have heta_gap : eta ≤ gap / (2 * nu * A) := min_le_right _ _
  have hscaled : eta * (2 * nu * A) ≤ gap :=
    (le_div_iff₀ hden_pos).mp heta_gap
  refine ⟨eta, heta_pos, heta_lt_one, ?_⟩
  dsimp [gap] at hgap_pos hscaled
  nlinarith



end PiExponent

end OAI

namespace OAI

namespace PiExponent

theorem exists_small_rational_sigma
    (m : ℕ) (α β θ : ℝ) (hα : α < 1) (hβ : β < 1) (hθ : θ < 1) :
    ∃ σ : ℚ, 0 < (σ : ℝ) ∧
      (1 + 3 * (σ : ℝ)) ^ (m + 1) * α < 1 ∧
      (1 + 3 * (σ : ℝ)) ^ m * β < 1 ∧
      (1 + (σ : ℝ)) * θ < 1 := by
  have hopenα : IsOpen {s : ℝ | (1 + 3 * s) ^ (m + 1) * α < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopenβ : IsOpen {s : ℝ | (1 + 3 * s) ^ m * β < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopenθ : IsOpen {s : ℝ | (1 + s) * θ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopen : IsOpen {s : ℝ |
      (1 + 3 * s) ^ (m + 1) * α < 1 ∧
      (1 + 3 * s) ^ m * β < 1 ∧
      (1 + s) * θ < 1} :=
    hopenα.inter (hopenβ.inter hopenθ)
  have hzero : (0 : ℝ) ∈ {s : ℝ |
      (1 + 3 * s) ^ (m + 1) * α < 1 ∧
      (1 + 3 * s) ^ m * β < 1 ∧
      (1 + s) * θ < 1} := by
    simpa using And.intro hα (And.intro hβ hθ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  obtain ⟨σ, hσ0, hσε⟩ := exists_rat_btwn hε
  have hσmem : (σ : ℝ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ0]
    exact hσε
  exact ⟨σ, hσ0, hball hσmem⟩

end PiExponent

end OAI

namespace OAI

open Filter Topology

namespace PiExponent

 theorem tendsto_nat_add_one_div_pow {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  simpa only [pow_one, pow_zero, ← add_div, zero_add] using h₁.add h₀

 theorem tendsto_pow_div_nat_add_one {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => r ^ n / ((n : ℝ) + 1)) atTop atTop := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) + 1) / r ^ n :=
    Filter.Eventually.of_forall fun n =>
      div_pos (by positivity) (pow_pos (zero_lt_one.trans hr) n)
  have hwithin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n)
      atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nat_add_one_div_pow hr, hpos⟩
  have hinv := hwithin.inv_tendsto_nhdsGT_zero
  change Tendsto (fun n : ℕ => (((n : ℝ) + 1) / r ^ n)⁻¹) atTop atTop at hinv
  simpa only [inv_div] using hinv

end PiExponent

end OAI

namespace OAI

noncomputable section

open Filter
open scoped Topology

namespace PiExponent

theorem dimensionK_le (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) ≤ C ^ m :=
  Nat.floor_le (pow_nonneg hC m)

theorem dimensionK_one_le (C : ℝ) (hC : 1 ≤ C) (m : ℕ) :
    1 ≤ ⌊C ^ m⌋₊ := by
  exact (Nat.one_le_floor_iff _).2 (one_le_pow₀ hC)

theorem dimensionW_pos (B : ℝ) (hB : 0 < B) (m : ℕ) :
    0 < (B ^ m)⁻¹ := by
  exact inv_pos.mpr (pow_pos hB m)

theorem dimensionV_pos (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    0 < (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) := by
  have hK : 0 < (⌊C ^ m⌋₊ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m))
  exact mul_pos (mul_pos (mul_pos (by norm_num) hK) (pow_pos htheta m))
    (dimensionW_pos B hB m)

theorem dimension_volume (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) * ((B ^ m)⁻¹ / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹)) *
      theta ^ m = 1 / 2 := by
  have hK : (⌊C ^ m⌋₊ : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m)))
  have ht : theta ^ m ≠ 0 := ne_of_gt (pow_pos htheta m)
  have hw : (B ^ m)⁻¹ ≠ 0 := ne_of_gt (dimensionW_pos B hB m)
  field_simp

theorem dimensionK_div_W_le (B C : ℝ) (hB : 0 < B) (hC : 0 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ ≤ (C * B) ^ m := by
  rw [div_inv_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (dimensionK_le C hC m) (pow_pos hB m).le

theorem dimensionV_geometric_lower (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (m : ℕ) (hlarge : 2 ≤ C ^ m) :
    (C * theta / B) ^ m ≤ (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) := by
  have hfloor : C ^ m < (⌊C ^ m⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK : C ^ m ≤ 2 * (⌊C ^ m⌋₊ : ℝ) := by linarith
  rw [div_pow, mul_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (pow_pos htheta m).le)
    (inv_pos.mpr (pow_pos hB m)).le

theorem dimension_volume_lt_one (theta C : ℝ) (htheta : 0 < theta)
    (hC : 0 ≤ C) (hsmall : C * theta < 1) (m : ℕ) (hm : 1 ≤ m) :
    (⌊C ^ m⌋₊ : ℝ) * theta ^ m < 1 := by
  calc
    (⌊C ^ m⌋₊ : ℝ) * theta ^ m ≤ C ^ m * theta ^ m :=
      mul_le_mul_of_nonneg_right (dimensionK_le C hC m) (pow_pos htheta m).le
    _ = (C * theta) ^ m := (mul_pow _ _ _).symm
    _ < 1 := pow_lt_one₀ (mul_nonneg hC htheta.le) hsmall (by omega)

theorem dimension_error_le (theta B C a b : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m : ℕ) (hlarge : 2 ≤ C ^ m) :
    (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ ≤
      (a * (m : ℝ) + b) / (C * theta / B) ^ m + 100 * (C * B) ^ m := by
  have hr : 0 < (C * theta / B) ^ m := by
    have hCp : 0 < C := by
      by_contra hn
      have hz : C = 0 := le_antisymm (le_of_not_gt hn) hC
      subst C
      rcases m with _ | m <;> norm_num at hlarge
    positivity
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity) hr
      (dimensionV_geometric_lower theta B C htheta hB m hlarge)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (dimensionK_div_W_le B C hB hC m) (by norm_num)

theorem dimension_collision_identity (theta A B C eta : ℝ)
    (htheta : 0 < theta) (hA : 0 < A) (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    eta ^ 2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m /
        (((m : ℝ) + 1) * (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) * A ^ m) =
      eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
  have hK : (⌊C ^ m⌋₊ : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m)))
  have ht : theta ^ m ≠ 0 := ne_of_gt (pow_pos htheta m)
  have hA' : A ^ m ≠ 0 := ne_of_gt (pow_pos hA m)
  have hB' : B ^ m ≠ 0 := ne_of_gt (pow_pos hB m)
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow]
  field_simp

theorem tendsto_dimension_error_majorant (theta B C a b : ℝ)
    (hB : 0 < B) (hC : 0 < C) (hsmall : C * B < 1)
    (hlarge : 1 < C * theta / B) :
    Tendsto (fun m : ℕ => (a * (m : ℝ) + b) / (C * theta / B) ^ m +
      100 * (C * B) ^ m) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hlarge
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hlarge
  have hlin : Tendsto (fun m : ℕ => (a * (m : ℝ) + b) /
      (C * theta / B) ^ m) atTop (𝓝 0) := by
    convert (h₁.const_mul a).add (h₀.const_mul b) using 1
    · ext m
      simp only [pow_one, pow_zero]
      ring
    · simp
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_pos hC hB).le hsmall
  simpa only [mul_zero, add_zero] using hlin.add (hgeom.const_mul 100)

theorem tendsto_dimension_collision (A B eta : ℝ)
    (hratio : 1 < B / A) (heta : 0 < eta) :
    Tendsto (fun m : ℕ => eta ^ 2 * (B / A) ^ m /
      (2 * ((m : ℝ) + 1))) atTop atTop := by
  have h := (tendsto_pow_div_nat_add_one hratio).const_mul_atTop
    (show 0 < eta ^ 2 / 2 by positivity)
  convert h using 1
  ext m
  rw [mul_div_mul_comm]

theorem exists_dimension_margin (theta A B C eta a b epsilon target : ℝ)
    (htheta : 0 < theta) (hB : 0 < B) (hC : 1 < C)
    (hsmall : C * B < 1) (hlarge : 1 < C * theta / B)
    (hratio : 1 < B / A) (heta : 0 < eta)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, 1 ≤ m ∧
      (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
  have herrors := (tendsto_dimension_error_majorant theta B C a b hB
    (zero_lt_one.trans hC) hsmall hlarge).eventually (gt_mem_nhds hepsilon)
  have hcollision := (tendsto_dimension_collision A B eta hratio heta).eventually
    (eventually_gt_atTop target)
  have hfloor := (tendsto_pow_atTop_atTop_of_one_lt hC).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hgood : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
      (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
    filter_upwards [herrors, hcollision, hfloor, eventually_ge_atTop 1]
      with m herror hcollision hfloor hm
    exact ⟨hm, (dimension_error_le theta B C a b htheta hB
      (zero_lt_one.trans hC).le ha hb m hfloor).trans_lt herror, hcollision⟩
  exact hgood.exists

end PiExponent

end

end OAI

namespace OAI.PiExponent

theorem exists_initial_scale (nu theta epsilon : ℝ) (_htheta : 0 < theta)
    (hepsilon : 0 < epsilon) :
    ∃ F0 : ℝ, 0 < F0 ∧ 2 / theta < F0 ∧ nu / F0 < epsilon / 3 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (2 / theta) (3 * nu / epsilon)))
  have hF : 1 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hthetaF : 2 / theta < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hnuF : 3 * nu / epsilon < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
  refine ⟨N, by linarith, hthetaF, ?_⟩
  apply (div_lt_iff₀ (show (0 : ℝ) < N by linarith)).2
  have := (div_lt_iff₀ hepsilon).mp hnuF
  nlinarith

end OAI.PiExponent


open OAI.PiExponent in
theorem params :
  ∀ ν : ℝ, 2 < ν → ∃ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1 := by
  intro nu hnu
  obtain ⟨tQ, AQ, BQ, CQ, htheta, hthetaA, hAB, hB1, hgap0, hC1, hBinv, hBC, hCtheta⟩ :=
    exists_rational_parameters nu hnu
  obtain ⟨etaR, heta, heta1, hgapeta⟩ := exists_eta_preserving_exponent_gap
    nu tQ AQ hnu (lt_trans htheta hthetaA) hgap0
  have A_pos : 0 < (AQ : ℝ) := lt_trans htheta hthetaA
  have B_pos : 0 < (BQ : ℝ) := lt_trans A_pos hAB
  have C_pos : 0 < (CQ : ℝ) := lt_trans zero_lt_one hC1
  have A_lt_one : (AQ : ℝ) < 1 := lt_trans hAB hB1
  have theta_lt_one : (tQ : ℝ) < 1 := lt_trans hthetaA A_lt_one
  have CB_lt_one : (CQ : ℝ) * BQ < 1 := by
    have h := (lt_div_iff₀ C_pos).mp hBinv
    simpa only [mul_comm] using h
  have one_lt_C_theta_div_B : 1 < (CQ : ℝ) * tQ / BQ := by
    apply (lt_div_iff₀ B_pos).2
    simpa using hBC
  have one_lt_B_div_A : 1 < (BQ : ℝ) / AQ := by
    apply (lt_div_iff₀ A_pos).2
    simpa using hAB
  let gap : ℝ := nu * ((AQ : ℝ) * (1 - etaR) - tQ) - (1 - tQ)
  have hgap : 0 < gap := hgapeta
  let eps : ℝ := min (gap / 2) (1 / 2)
  have epsPos : 0 < eps := lt_min (by positivity) (by norm_num)
  have epsGap : eps < gap := (min_le_left _ _).trans_lt (by linarith)
  have epsHalf : eps ≤ 1 / 2 := min_le_right _ _
  obtain ⟨F, Fpos, Ftheta, Fmargin⟩ := exists_initial_scale nu tQ eps htheta epsPos
  let lambda := Real.log 4 + 4
  let coeff := Real.log 2 / 4
  have lambdaPos : 0 < lambda := by dsimp [lambda]; positivity
  have coeffPos : 0 < coeff := by dsimp [coeff]; positivity
  obtain ⟨m, hm, dim, coll⟩ := exists_dimension_margin
    tQ AQ BQ CQ etaR (lambda * F) (2 * Real.log 2)
    (eps / 3) (2 / coeff) htheta B_pos hC1
    CB_lt_one one_lt_C_theta_div_B one_lt_B_div_A heta
    (mul_pos lambdaPos Fpos).le (by positivity) (by positivity)
  let K := ⌊(CQ : ℝ) ^ m⌋₊
  have centers : (K : ℝ) * (tQ : ℝ) ^ m < 1 :=
    dimension_volume_lt_one tQ CQ htheta C_pos.le hCtheta m hm
  obtain ⟨sig, sigPos, sigVol, sigK, sigTheta⟩ :=
    exists_small_rational_sigma m (1 / 2) ((K : ℝ) * (tQ : ℝ) ^ m)
      tQ (by norm_num) centers theta_lt_one
  have collision : 2 < coeff *
      (etaR ^ 2 * (K : ℝ) * (tQ : ℝ) ^ m /
        (((m : ℝ) + 1) * (2 * (⌊(CQ : ℝ) ^ m⌋₊ : ℝ) * (tQ : ℝ) ^ m * ((BQ : ℝ) ^ m)⁻¹) * (AQ : ℝ) ^ m)) := by
    dsimp only [K]
    rw [dimension_collision_identity tQ AQ BQ CQ etaR
      htheta A_pos B_pos hC1.le]
    exact (div_lt_iff₀ coeffPos).mp coll |>.trans_eq (mul_comm _ _)
  exact ⟨tQ, AQ, BQ, CQ, sig, etaR, eps, F, m,
    htheta, hthetaA, hAB, hB1, hC1, hBinv,
    hBC, hCtheta, heta, heta1, epsPos, epsHalf,
    epsGap, Ftheta, Fmargin, hm, dim, collision, sigPos, sigVol, sigK, sigTheta⟩


theorem select :
  ∀ ν : ℝ, 0 < ν →
    (∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν)) →
    ∀ (m : ℕ) (X D : ℝ), ∃ (p : ℕ → ℤ) (q : ℕ → ℕ), ∀ n < m,
      let w := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      2 ≤ q n ∧ p n ≠ 0 ∧
        |Real.pi - (p n : ℝ) / q n| ≤ (q n : ℝ) ^ (-ν) ∧
        X < w n ∧ D * ((List.range n).reverse.map w).prod < w n := by
  intro ν hν happ m X D
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ => 0, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨p, q, hpq⟩ := ih
    set P : ℝ := D * ((List.range m).reverse.map (fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ))).prod with hP
    set M : ℝ := max X P + 1 with hM
    obtain ⟨p', q', hQ, happr⟩ := happ (⌈Real.exp M⌉₊ + 2)
    have hq2 : 2 ≤ q' := by omega
    have hq'pos : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    have hlog : M < (Nat.ceil (Real.log q') : ℝ) := by
      have h1 : Real.exp M < (q' : ℝ) := by
        have := Nat.le_ceil (Real.exp M)
        have h2 : ((⌈Real.exp M⌉₊ + 2 : ℕ) : ℝ) ≤ q' := by exact_mod_cast hQ
        push_cast at h2
        linarith
      have h3 : M < Real.log q' := by
        rw [Real.lt_log_iff_exp_lt hq'pos]; exact h1
      exact lt_of_lt_of_le h3 (Nat.le_ceil _)
    have hp' : p' ≠ 0 := by
      rintro rfl
      have hle : (q' : ℝ) ^ (-ν) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ q')) (by linarith)
      simp at happr
      have := Real.pi_gt_three
      rw [abs_of_pos Real.pi_pos] at happr
      linarith
    refine ⟨Function.update p m p', Function.update q m q', ?_⟩
    intro n hn
    have hprod : ∀ k ≤ m, ((List.range k).reverse.map
        (fun i : ℕ => (Nat.ceil (Real.log ((Function.update q m q' i : ℕ) : ℝ)) : ℝ))).prod =
        ((List.range k).reverse.map (fun i : ℕ => (Nat.ceil (Real.log (q i : ℝ)) : ℝ))).prod := by
      intro k hk
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_reverse, List.mem_range] at hi
      rw [Function.update_of_ne (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · have := hpq n hlt
      simp only [] at this ⊢
      rw [hprod n hlt.le, Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne]
      exact this
    · simp only []
      rw [hprod n le_rfl, Function.update_self, Function.update_self]
      refine ⟨hq2, hp', happr, ?_, ?_⟩
      · have := le_max_left X P; linarith
      · have := le_max_right X P; rw [← hP]; linarith


theorem excl (hfull : H1) (hloss : H2) :
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∃ i < m, (q i : ℝ) ^ (-ν) < |Real.pi - (p i : ℝ) / q i| := by
  revert hfull hloss
  intro hfull hloss ν hν θ A B C σ η ε F m
  dsimp only
  intro hpar p q hblock
  by_contra h
  push Not at h
  obtain ⟨L, hL⟩ := hloss ν hν θ A B C σ η ε F m hpar p q hblock h
  obtain ⟨H, hHL, hH⟩ := hfull ν hν θ A B C σ η ε F m hpar p q hblock L
  exact hL H hHL hH

theorem pi_exp (hexcl :
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∃ i < m, (q i : ℝ) ^ (-ν) < |Real.pi - (p i : ℝ) / q i|) :
  ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
    ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := by
  revert hexcl
  have hpar := params
  have hselect := select
  revert hpar hselect
  intro hpar hselect hexcl
  intro ν hν
  by_contra h
  push Not at h
  have hbad (Q : ℕ) : ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) := by
    obtain ⟨p, q, hq, he⟩ := h (max Q 2) (le_max_right _ _)
    exact ⟨p, q, le_trans (le_max_left _ _) hq, he.le⟩
  obtain ⟨θ, A, B, C, σ, η, ε, F, m, hm⟩ := hpar ν hν
  have noBlock := hexcl ν hν θ A B C σ η ε F m hm
  let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
  let w : ℝ := ((B : ℝ) ^ m)⁻¹
  let v : ℝ := 2 * K * (θ : ℝ)^m * w
  let S : ℝ := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
  let X : ℝ := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
  let D : ℝ := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
    (max 1 (max v (1 / θ) / min w 1))^(m+1)
  obtain ⟨p, q, hq⟩ := hselect ν (by linarith) hbad m X D
  obtain ⟨i, hi, hlarge⟩ := noBlock p q (fun i hi => by
    obtain ⟨hden, hnum, _, hx, hd⟩ := hq i hi
    exact ⟨hden, hnum, hx, hd⟩)
  exact (not_lt_of_ge (hq i hi).2.2.1) hlarge


private lemma abs_sin_pos_of_pos_nat {m : ℕ} (hm : 1 ≤ m) : 0 < |Real.sin (m : ℝ)| := by
  refine abs_pos.mpr fun h => ?_
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk_ne : k ≠ 0 := by
    rintro rfl
    have hm0 : (m : ℝ) = 0 := by simpa using hk.symm
    have : m = 0 := Nat.cast_eq_zero.mp hm0
    omega
  refine irrational_pi ⟨(m : ℚ) / (k : ℚ), ?_⟩
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
  push_cast; field_simp; linarith

private lemma abs_cos_pos_of_pos_nat {m : ℕ} : 0 < |Real.cos (m : ℝ)| := by
  refine abs_pos.mpr fun h => ?_
  rw [Real.cos_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2k : (2 * k + 1 : ℤ) ≠ 0 := by omega
  refine irrational_pi ⟨(2 * (m : ℚ)) / (2 * k + 1 : ℚ), ?_⟩
  have hR : ((2 * k + 1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2k
  push_cast at hR ⊢; field_simp; linarith

private lemma signed_dist_lb
    (hpi : ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
      c * (q : ℝ) ^ (-(1 + ε)) ≤ |(p : ℝ) - (q : ℝ) * Real.pi| := by
  obtain ⟨Q, hQ2, hbound⟩ := hpi (2 + ε) (by linarith)
  have hsmall_ex : ∃ c0 : ℝ, 0 < c0 ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → q < Q →
      c0 ≤ |(p : ℝ) - (q : ℝ) * Real.pi| := by
    let g : ℕ → ℝ := fun q =>
      if q = 0 then 1 else |(round ((q : ℝ) * Real.pi) : ℝ) - (q : ℝ) * Real.pi|
    have hg_pos : ∀ q ∈ Finset.Ico 1 Q, 0 < g q := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      have hq0 : q ≠ 0 := by omega
      simp only [g, hq0, ↓reduceIte, abs_pos]
      intro heq
      refine irrational_pi ⟨(round ((q : ℝ) * Real.pi) : ℚ) / (q : ℚ), ?_⟩
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      push_cast; field_simp; linarith
    have hne : (Finset.Ico 1 Q).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨qmin, hqmin_mem, hqmin⟩ := Finset.exists_min_image (Finset.Ico 1 Q) g hne
    refine ⟨g qmin, hg_pos qmin hqmin_mem, fun p q hq1 hqQ => ?_⟩
    have hq0 : q ≠ 0 := by omega
    have hle1 : g qmin ≤ g q := hqmin q (Finset.mem_Ico.mpr ⟨hq1, hqQ⟩)
    simp only [g, hq0, ↓reduceIte] at hle1
    have hround : |(round ((q : ℝ) * Real.pi) : ℝ) - (q : ℝ) * Real.pi| ≤
        |(p : ℝ) - (q : ℝ) * Real.pi| := by
      rw [abs_sub_comm (round _ : ℝ), abs_sub_comm (p : ℝ)]
      exact round_le ((q : ℝ) * Real.pi) p
    exact hle1.trans hround
  obtain ⟨c0, hc0_pos, hc0⟩ := hsmall_ex
  refine ⟨min c0 1, lt_min hc0_pos one_pos, fun p q hq1 => ?_⟩
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  by_cases hqQ : Q ≤ q
  · have hb := hbound p q hqQ
    have hmul := mul_le_mul_of_nonneg_left hb hqR_pos.le
    have hlhs : (q : ℝ) * (q : ℝ) ^ (-(2 + ε)) = (q : ℝ) ^ (-(1 + ε)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hqR_pos]; congr 1; ring
    have hrhs : (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)| = |(p : ℝ) - (q : ℝ) * Real.pi| := by
      rw [abs_sub_comm (p : ℝ)]
      calc (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)|
          = |(q : ℝ) * (Real.pi - (p : ℝ) / (q : ℝ))| := by rw [abs_mul, abs_of_pos hqR_pos]
        _ = |(q : ℝ) * Real.pi - (p : ℝ)| := by congr 1; field_simp
    rw [hlhs, hrhs] at hmul
    calc min c0 1 * (q : ℝ) ^ (-(1 + ε))
        ≤ 1 * (q : ℝ) ^ (-(1 + ε)) := by gcongr; exact min_le_right _ _
      _ = (q : ℝ) ^ (-(1 + ε)) := one_mul _
      _ ≤ |(p : ℝ) - (q : ℝ) * Real.pi| := hmul
  · have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hrpow_le1 : (q : ℝ) ^ (-(1 + ε)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos one_pos hq_ge1 (by linarith : -(1 + ε) ≤ 0)
    calc min c0 1 * (q : ℝ) ^ (-(1 + ε))
        ≤ c0 * 1 := by gcongr; exact min_le_left _ _
      _ = c0 := mul_one _
      _ ≤ |(p : ℝ) - (q : ℝ) * Real.pi| := hc0 p q hq1 (by omega)

private lemma harmonic_le_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hk1R : (0 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast (show 0 < k + 1 by omega)
        have h1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))) := by
          have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = -(1 / ((k + 1 : ℕ) : ℝ)) + 1 := by
            push_cast; field_simp; ring
          rw [heq]; exact Real.add_one_le_exp _
        have hlog := Real.log_le_log (div_pos hkR hk1R) h1
        rw [Real.log_div hkR.ne' hk1R.ne', Real.log_exp] at hlog
        linarith
      linarith [ih hk1]

private lemma sum_inv_subset_le_harmonic (M : ℕ) (hM : 1 ≤ M) (T : Finset ℕ)
    (hTpos : ∀ r ∈ T, 1 ≤ r) (hTcard : T.card ≤ M) :
    ∑ r ∈ T, (1 : ℝ) / (r : ℝ) ≤ ∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (r : ℝ) := by
  have hMR_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let T_in := T ∩ Finset.Icc 1 M
  let T_out := T \ Finset.Icc 1 M
  let R_miss := Finset.Icc 1 M \ T
  have hcard_eq : T_out.card ≤ R_miss.card := by
    have h1 : T_out.card + T_in.card = T.card := Finset.card_sdiff_add_card_inter T (Finset.Icc 1 M)
    have h2 : R_miss.card + (Finset.Icc 1 M ∩ T).card = (Finset.Icc 1 M).card :=
      Finset.card_sdiff_add_card_inter (Finset.Icc 1 M) T
    have hcomm : Finset.Icc 1 M ∩ T = T_in := Finset.inter_comm _ _
    rw [hcomm] at h2
    have h3 : (Finset.Icc 1 M).card = M := by simp
    omega
  have hout_le : ∑ r ∈ T_out, (1 : ℝ) / (r : ℝ) ≤ (T_out.card : ℝ) * (1 / (M : ℝ)) := by
    calc ∑ r ∈ T_out, (1 : ℝ) / (r : ℝ)
        ≤ ∑ _r ∈ T_out, (1 : ℝ) / (M : ℝ) := Finset.sum_le_sum fun r hr => by
          have hrT : r ∈ T := (Finset.mem_sdiff.mp hr).1
          have hrN : r ∉ Finset.Icc 1 M := (Finset.mem_sdiff.mp hr).2
          have hrpos : 1 ≤ r := hTpos r hrT
          have hrgt : M < r := by simp only [Finset.mem_Icc, not_and_or, not_le] at hrN; omega
          exact one_div_le_one_div_of_le hMR_pos (by exact_mod_cast hrgt.le)
      _ = _ := by simp
  have hmiss_ge : (R_miss.card : ℝ) * (1 / (M : ℝ)) ≤ ∑ r ∈ R_miss, (1 : ℝ) / (r : ℝ) := by
    calc (R_miss.card : ℝ) * (1 / (M : ℝ))
        = ∑ _r ∈ R_miss, (1 : ℝ) / (M : ℝ) := by simp
      _ ≤ ∑ r ∈ R_miss, (1 : ℝ) / (r : ℝ) := Finset.sum_le_sum fun r hr => by
          have hrI : r ∈ Finset.Icc 1 M := (Finset.mem_sdiff.mp hr).1
          exact one_div_le_one_div_of_le
            (by exact_mod_cast (Finset.mem_Icc.mp hrI).1)
            (by exact_mod_cast (Finset.mem_Icc.mp hrI).2)
  have hsumT : (∑ r ∈ T_out, (1 : ℝ) / (r : ℝ)) + (∑ r ∈ T_in, (1 : ℝ) / (r : ℝ)) =
      ∑ r ∈ T, (1 : ℝ) / (r : ℝ) := by
    have h := Finset.sum_sdiff (s₁ := T_in) (s₂ := T) (f := fun r => (1 : ℝ) / (r : ℝ))
      Finset.inter_subset_left
    have heq : T \ T_in = T_out := by ext x; simp [T_in, T_out]
    rwa [heq] at h
  have hsumI : (∑ r ∈ R_miss, (1 : ℝ) / (r : ℝ)) + (∑ r ∈ T_in, (1 : ℝ) / (r : ℝ)) =
      ∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (r : ℝ) := by
    have h := Finset.sum_sdiff (s₁ := T_in) (s₂ := Finset.Icc 1 M) (f := fun r => (1 : ℝ) / (r : ℝ))
      Finset.inter_subset_right
    have heq : Finset.Icc 1 M \ T_in = R_miss := by ext x; simp [T_in, R_miss]
    rwa [heq] at h
  have hcardR : (T_out.card : ℝ) * (1 / (M : ℝ)) ≤ (R_miss.card : ℝ) * (1 / (M : ℝ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_eq) (by positivity)
  linarith

private lemma summable_inv_pow_abs_sin
    (hpi : ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|)
    (s : ℝ) (hs : 1 < s) :
    Summable (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ s * |Real.sin ((m + 1 : ℕ) : ℝ)|)) := by
  let f : ℕ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) ^ s * |Real.sin (m : ℝ)|)
  suffices hsum : Summable (fun m : ℕ => f (m + 1)) by exact hsum
  let ε : ℝ := (s - 1) / 3
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨c, hc_pos, hc⟩ := signed_dist_lb hpi ε hε_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let Cconst : ℝ := (Real.pi / min 1 c) * (2 : ℝ) ^ (1 + ε) * (3 + 2 / ε)
  have hC_pos : 0 < Cconst := by positivity
  have hblock : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.Ico M (2 * M), f m ≤ Cconst * (M : ℝ) ^ (-ε) := by
    intro M hM
    have hMR_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    let near : ℕ → ℤ := fun m => round ((m : ℝ) / Real.pi)
    let d : ℕ → ℝ := fun m => (m : ℝ) - (near m : ℝ) * Real.pi
    have hd_abs : ∀ m : ℕ, |d m| ≤ Real.pi / 2 := by
      intro m
      have h1 : |(m : ℝ) / Real.pi - (near m : ℝ)| ≤ 1 / 2 := abs_sub_round _
      calc |d m| = |Real.pi * ((m : ℝ) / Real.pi - (near m : ℝ))| := by
              congr 1; dsimp [d]; field_simp
        _ = Real.pi * |(m : ℝ) / Real.pi - (near m : ℝ)| := by rw [abs_mul, abs_of_pos hpi_pos]
        _ ≤ Real.pi * (1 / 2) := by gcongr
        _ = Real.pi / 2 := by ring
    have hd_sin : ∀ m : ℕ, (2 / Real.pi) * |d m| ≤ |Real.sin (m : ℝ)| := by
      intro m
      have h2 : |Real.sin (m : ℝ)| = |Real.sin (d m)| := by
        have hm_eq : (m : ℝ) = d m + (near m : ℝ) * Real.pi := by dsimp [d]; ring
        rw [hm_eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [h2]
      have h3 : |Real.sin (d m)| = Real.sin |d m| := by
        have hnn : 0 ≤ Real.sin |d m| :=
          Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hd_abs m])
        rcases le_or_gt 0 (d m) with hp | hn
        · rw [abs_of_nonneg hp, abs_of_nonneg (by rwa [abs_of_nonneg hp] at hnn)]
        · rw [abs_of_neg hn, Real.sin_neg] at hnn ⊢
          exact abs_of_nonpos (by linarith)
      rw [h3]
      exact Real.mul_le_sin (abs_nonneg _) (hd_abs m)
    let δ0 : ℝ := min 1 c * ((2 * M : ℕ) : ℝ) ^ (-(1 + ε))
    have hδ0_pos : 0 < δ0 := mul_pos (lt_min one_pos hc_pos) (Real.rpow_pos_of_pos (by positivity) _)
    let δ : ℝ := δ0 / 2
    have hδ_pos : 0 < δ := half_pos hδ0_pos
    have hsep : ∀ m1 ∈ Finset.Ico M (2 * M), ∀ m2 ∈ Finset.Ico M (2 * M),
        m1 ≠ m2 → δ0 ≤ |d m1 - d m2| := by
      intro m1 hm1 m2 hm2 hne
      have hm1_ub : m1 < 2 * M := (Finset.mem_Ico.mp hm1).2
      have hm1_lb : M ≤ m1 := (Finset.mem_Ico.mp hm1).1
      have hm2_ub : m2 < 2 * M := (Finset.mem_Ico.mp hm2).2
      have hm2_lb : M ≤ m2 := (Finset.mem_Ico.mp hm2).1
      have hdiff_eq : d m1 - d m2 = ((m1 : ℤ) - (m2 : ℤ) : ℝ) - ((near m1 - near m2 : ℤ) : ℝ) * Real.pi := by
        dsimp [d]; push_cast; ring
      by_cases hk : near m1 = near m2
      · rw [hdiff_eq, hk, sub_self, Int.cast_zero, zero_mul, sub_zero]
        have h1Z : (1 : ℤ) ≤ |(m1 : ℤ) - (m2 : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
        have h1 : (1 : ℝ) ≤ |((m1 : ℤ) - (m2 : ℤ) : ℝ)| := by exact_mod_cast h1Z
        have h2M_ge1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * M by omega)
        have hpow_le1 : ((2 * M : ℕ) : ℝ) ^ (-(1 + ε)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos one_pos h2M_ge1 (by linarith : -(1 + ε) ≤ 0)
        calc δ0 = min 1 c * ((2 * M : ℕ) : ℝ) ^ (-(1 + ε)) := rfl
          _ ≤ 1 * 1 := by gcongr; exact min_le_left _ _
          _ = 1 := one_mul 1
          _ ≤ _ := h1
      · let qk : ℕ := (near m1 - near m2).natAbs
        have hqk_pos : 1 ≤ qk := Int.natAbs_pos.mpr (sub_ne_zero.mpr hk)
        have hqk_le : qk ≤ 2 * M := by
          have hsubZ : |(m1 : ℤ) - (m2 : ℤ)| ≤ (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          have hsub_ub : |((m1 : ℤ) - (m2 : ℤ) : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hsubZ
          have hd_ub : |d m1 - d m2| ≤ Real.pi := by
            calc |d m1 - d m2| ≤ |d m1| + |d m2| := abs_sub _ _
              _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add (hd_abs m1) (hd_abs m2)
              _ = Real.pi := by ring
          have hkpi : (qk : ℝ) * Real.pi ≤ (M : ℝ) + Real.pi := by
            have htri : |((near m1 - near m2 : ℤ) : ℝ) * Real.pi| ≤
                |d m1 - d m2| + |((m1 : ℤ) - (m2 : ℤ) : ℝ)| := by
              have : ((near m1 - near m2 : ℤ) : ℝ) * Real.pi =
                  ((m1 : ℤ) - (m2 : ℤ) : ℝ) - (d m1 - d m2) := by linarith [hdiff_eq]
              rw [this]
              calc |((m1 : ℤ) - (m2 : ℤ) : ℝ) - (d m1 - d m2)|
                  ≤ |((m1 : ℤ) - (m2 : ℤ) : ℝ)| + |d m1 - d m2| := abs_sub _ _
                _ = |d m1 - d m2| + |((m1 : ℤ) - (m2 : ℤ) : ℝ)| := add_comm _ _
            have hqk_eq : (qk : ℝ) * Real.pi = |((near m1 - near m2 : ℤ) : ℝ) * Real.pi| := by
              rw [abs_mul, abs_of_pos hpi_pos]
              congr 1
              rw [← Int.cast_abs]
              have : (qk : ℤ) = |near m1 - near m2| := Int.natCast_natAbs _
              exact_mod_cast this
            linarith
          have hqkR_le : (qk : ℝ) ≤ (2 * M : ℕ) := by
            have hMR1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            push_cast; nlinarith
          exact_mod_cast hqkR_le
        have hdist_eq : |d m1 - d m2| =
            |((if 0 ≤ near m1 - near m2 then (m1 : ℤ) - m2 else (m2 : ℤ) - m1 : ℤ) : ℝ) -
              (qk : ℝ) * Real.pi| := by
          rw [hdiff_eq]
          by_cases hnn : 0 ≤ near m1 - near m2
          · simp only [hnn, ↓reduceIte]
            have hqkR : (qk : ℝ) = ((near m1 - near m2 : ℤ) : ℝ) := by
              have : (qk : ℤ) = near m1 - near m2 := Int.natAbs_of_nonneg hnn
              exact_mod_cast this
            rw [hqkR]; push_cast; rfl
          · simp only [hnn, ↓reduceIte]
            have hqkR : (qk : ℝ) = -((near m1 - near m2 : ℤ) : ℝ) := by
              have : (qk : ℤ) = -(near m1 - near m2) := by omega
              exact_mod_cast this
            rw [hqkR, ← abs_neg]; congr 1; push_cast; ring
        rw [hdist_eq]
        have hlb := hc (if 0 ≤ near m1 - near m2 then (m1 : ℤ) - m2 else (m2 : ℤ) - m1) qk hqk_pos
        calc δ0 = min 1 c * ((2 * M : ℕ) : ℝ) ^ (-(1 + ε)) := rfl
          _ ≤ c * (qk : ℝ) ^ (-(1 + ε)) := by
            apply mul_le_mul (min_le_right _ _)
            · exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < qk by omega))
                (by exact_mod_cast hqk_le) (by linarith)
            · positivity
            · linarith
          _ ≤ _ := hlb
    let bucket : ℕ → ℤ := fun m => ⌊d m / δ⌋
    have hbucket_inj : Set.InjOn bucket (Finset.Ico M (2 * M) : Set ℕ) := by
      intro m1 hm1 m2 hm2 heq
      by_contra hne
      have h1 : (bucket m1 : ℝ) ≤ d m1 / δ ∧ d m1 / δ < (bucket m1 : ℝ) + 1 :=
        ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h2 : (bucket m2 : ℝ) ≤ d m2 / δ ∧ d m2 / δ < (bucket m2 : ℝ) + 1 :=
        ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      rw [heq] at h1
      have hdiv : |d m1 / δ - d m2 / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hdiv
      have hge := hsep m1 hm1 m2 hm2 hne
      dsimp [δ] at hdiv
      linarith
    let S := Finset.Ico M (2 * M)
    let S0 := S.filter fun m => bucket m = 0 ∨ bucket m = -1
    let Sp := S.filter fun m => 1 ≤ bucket m
    let Sn := S.filter fun m => bucket m ≤ -2
    have hsum_split : ∑ m ∈ S, (1 : ℝ) / |d m| ≤
        (∑ m ∈ S0, (1 : ℝ) / |d m|) + (∑ m ∈ Sp, (1 : ℝ) / |d m|) + (∑ m ∈ Sn, (1 : ℝ) / |d m|) := by
      have hnn : ∀ m, 0 ≤ (1 : ℝ) / |d m| := fun m => by positivity
      have hcov : S ⊆ (S0 ∪ Sp) ∪ Sn := by
        intro m hm
        simp only [S0, Sp, Sn, Finset.mem_union, Finset.mem_filter]
        by_cases h1 : 1 ≤ bucket m
        · exact Or.inl (Or.inr ⟨hm, h1⟩)
        · by_cases h2 : bucket m ≤ -2
          · exact Or.inr ⟨hm, h2⟩
          · exact Or.inl (Or.inl ⟨hm, by omega⟩)
      have hu1 : ∑ m ∈ (S0 ∪ Sp) ∪ Sn, (1 : ℝ) / |d m| ≤
          (∑ m ∈ S0 ∪ Sp, (1 : ℝ) / |d m|) + (∑ m ∈ Sn, (1 : ℝ) / |d m|) := by
        have h := Finset.sum_union_inter (s₁ := S0 ∪ Sp) (s₂ := Sn) (f := fun m => (1 : ℝ) / |d m|)
        have hi : 0 ≤ ∑ m ∈ (S0 ∪ Sp) ∩ Sn, (1 : ℝ) / |d m| := Finset.sum_nonneg fun m _ => hnn m
        linarith
      have hu2 : ∑ m ∈ S0 ∪ Sp, (1 : ℝ) / |d m| ≤
          (∑ m ∈ S0, (1 : ℝ) / |d m|) + (∑ m ∈ Sp, (1 : ℝ) / |d m|) := by
        have h := Finset.sum_union_inter (s₁ := S0) (s₂ := Sp) (f := fun m => (1 : ℝ) / |d m|)
        have hi : 0 ≤ ∑ m ∈ S0 ∩ Sp, (1 : ℝ) / |d m| := Finset.sum_nonneg fun m _ => hnn m
        linarith
      calc ∑ m ∈ S, (1 : ℝ) / |d m|
          ≤ ∑ m ∈ (S0 ∪ Sp) ∪ Sn, (1 : ℝ) / |d m| :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => hnn _)
        _ ≤ _ := by linarith
    have hS0_le : ∑ m ∈ S0, (1 : ℝ) / |d m| ≤ 2 / δ0 := by
      have hcard : S0.card ≤ 2 := by
        have himg : S0.image bucket ⊆ {0, -1} := by
          intro b hb
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
          simpa using (Finset.mem_filter.mp hm).2
        have hinj : Set.InjOn bucket (S0 : Set ℕ) :=
          hbucket_inj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
        calc S0.card = (S0.image bucket).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({0, -1} : Finset ℤ).card := Finset.card_le_card himg
          _ ≤ 2 := by decide
      have heach : ∀ m ∈ S0, (1 : ℝ) / |d m| ≤ 1 / δ0 := by
        intro m hm
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        have hm_ub : m < 2 * M := (Finset.mem_Ico.mp hmS).2
        have hm1 : 1 ≤ m := le_trans hM (Finset.mem_Ico.mp hmS).1
        have hdm_lb : δ0 ≤ |d m| := by
          by_cases hnk : near m = 0
          · have : d m = m := by simp [d, hnk]
            rw [this, abs_of_pos (by exact_mod_cast (show 0 < m by omega))]
            have h2M1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * M by omega)
            have hpow : ((2 * M : ℕ) : ℝ) ^ (-(1 + ε)) ≤ 1 := by
              simpa using Real.rpow_le_rpow_of_nonpos one_pos h2M1 (by linarith : -(1 + ε) ≤ 0)
            calc δ0 = min 1 c * ((2 * M : ℕ) : ℝ) ^ (-(1 + ε)) := rfl
              _ ≤ 1 * 1 := by gcongr; exact min_le_left _ _
              _ = 1 := one_mul 1
              _ ≤ (m : ℝ) := by exact_mod_cast hm1
          · let qk : ℕ := (near m).natAbs
            have hqk1 : 1 ≤ qk := Int.natAbs_pos.mpr hnk
            have hqk_le : qk ≤ 2 * M := by
              have h1 : (qk : ℝ) * Real.pi ≤ (m : ℝ) + Real.pi / 2 := by
                have heq : (near m : ℝ) * Real.pi = (m : ℝ) - d m := by dsimp [d]; ring
                have h2 : |(near m : ℝ) * Real.pi| ≤ (m : ℝ) + Real.pi / 2 := by
                  rw [heq]
                  calc |(m : ℝ) - d m| ≤ |(m : ℝ)| + |d m| := abs_sub _ _
                    _ = (m : ℝ) + |d m| := by rw [abs_of_nonneg (Nat.cast_nonneg m)]
                    _ ≤ (m : ℝ) + Real.pi / 2 := by gcongr; exact hd_abs m
                have h3 : (qk : ℝ) * Real.pi = |(near m : ℝ) * Real.pi| := by
                  rw [abs_mul, abs_of_pos hpi_pos]
                  congr 1; rw [← Int.cast_abs]
                  have : (qk : ℤ) = |near m| := Int.natCast_natAbs _
                  exact_mod_cast this
                linarith
              have hqkR_le : (qk : ℝ) ≤ (2 * M : ℕ) := by
                have hmR : (m : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hm_ub
                have hMR1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
                push_cast; nlinarith
              exact_mod_cast hqkR_le
            have hdm_eq : |d m| = |((if 0 ≤ near m then (m : ℤ) else -(m : ℤ) : ℤ) : ℝ) - (qk : ℝ) * Real.pi| := by
              dsimp [d]
              by_cases hnn : 0 ≤ near m
              · simp only [hnn, ↓reduceIte]
                have hqkR : (qk : ℝ) = (near m : ℝ) := by
                  have : (qk : ℤ) = near m := Int.natAbs_of_nonneg hnn
                  exact_mod_cast this
                rw [hqkR]; push_cast; rfl
              · simp only [hnn, ↓reduceIte]
                have hqkR : (qk : ℝ) = -(near m : ℝ) := by
                  have : (qk : ℤ) = -near m := by omega
                  exact_mod_cast this
                rw [hqkR, ← abs_neg]; congr 1; push_cast; ring
            rw [hdm_eq]
            calc δ0 = min 1 c * ((2 * M : ℕ) : ℝ) ^ (-(1 + ε)) := rfl
              _ ≤ c * (qk : ℝ) ^ (-(1 + ε)) := by
                apply mul_le_mul (min_le_right _ _)
                · exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < qk by omega))
                    (by exact_mod_cast hqk_le) (by linarith)
                · positivity
                · linarith
              _ ≤ _ := hc _ qk hqk1
        exact one_div_le_one_div_of_le hδ0_pos hdm_lb
      calc ∑ m ∈ S0, (1 : ℝ) / |d m|
          ≤ ∑ _m ∈ S0, (1 : ℝ) / δ0 := Finset.sum_le_sum heach
        _ = (S0.card : ℝ) * (1 / δ0) := by simp
        _ ≤ 2 * (1 / δ0) := by gcongr; exact_mod_cast hcard
        _ = 2 / δ0 := by ring
    have hSp_le : ∑ m ∈ Sp, (1 : ℝ) / |d m| ≤ (1 / δ) * (1 + Real.log (M : ℝ)) := by
      let rank : ℕ → ℕ := fun m => (bucket m).toNat
      have hrank_inj : Set.InjOn rank (Sp : Set ℕ) := by
        intro m1 hm1 m2 hm2 heq
        have hb1 : 1 ≤ bucket m1 := (Finset.mem_filter.mp hm1).2
        have hb2 : 1 ≤ bucket m2 := (Finset.mem_filter.mp hm2).2
        have hbeq : bucket m1 = bucket m2 := by
          have : ((bucket m1).toNat : ℤ) = ((bucket m2).toNat : ℤ) := congrArg _ heq
          omega
        exact hbucket_inj (Finset.mem_filter.mp hm1).1 (Finset.mem_filter.mp hm2).1 hbeq
      have hrank_pos : ∀ m ∈ Sp, 1 ≤ rank m := fun m hm => by
        have := (Finset.mem_filter.mp hm).2; dsimp [rank]; omega
      have hsum_card : (Sp.image rank).card ≤ M := by
        calc (Sp.image rank).card ≤ Sp.card := Finset.card_image_le
          _ ≤ S.card := Finset.card_filter_le _ _
          _ = M := by simp [S]; omega
      calc ∑ m ∈ Sp, (1 : ℝ) / |d m|
          ≤ ∑ m ∈ Sp, (1 / δ) * ((1 : ℝ) / (rank m : ℝ)) := Finset.sum_le_sum fun m hm => by
            have hb : 1 ≤ bucket m := (Finset.mem_filter.mp hm).2
            have hd_ge : (rank m : ℝ) * δ ≤ d m := by
              have hfl : (bucket m : ℝ) ≤ d m / δ := Int.floor_le _
              have hcast : (rank m : ℝ) = (bucket m : ℝ) := by
                have : (rank m : ℤ) = bucket m := Int.toNat_of_nonneg (by omega)
                exact_mod_cast this
              rw [hcast]; exact (le_div_iff₀ hδ_pos).mp hfl
            have hr_pos : (0 : ℝ) < (rank m : ℝ) * δ :=
              mul_pos (by exact_mod_cast hrank_pos m hm) hδ_pos
            calc (1 : ℝ) / |d m| ≤ 1 / ((rank m : ℝ) * δ) :=
                  one_div_le_one_div_of_le hr_pos (hd_ge.trans (le_abs_self _))
              _ = (1 / δ) * ((1 : ℝ) / (rank m : ℝ)) := by field_simp
        _ = (1 / δ) * ∑ m ∈ Sp, (1 : ℝ) / (rank m : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = (1 / δ) * ∑ r ∈ Sp.image rank, (1 : ℝ) / (r : ℝ) := by
            congr 1; exact (Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / (r : ℝ)) (g := rank) fun x hx y hy h => hrank_inj hx hy h).symm
        _ ≤ (1 / δ) * ∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (r : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_inv_subset_le_harmonic M hM _
              (fun r hr => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr; exact hrank_pos m hm) hsum_card
        _ ≤ (1 / δ) * (1 + Real.log (M : ℝ)) := by gcongr; exact harmonic_le_log M hM
    have hSn_le : ∑ m ∈ Sn, (1 : ℝ) / |d m| ≤ (1 / δ) * (1 + Real.log (M : ℝ)) := by
      let rank : ℕ → ℕ := fun m => (-bucket m - 1).toNat
      have hrank_inj : Set.InjOn rank (Sn : Set ℕ) := by
        intro m1 hm1 m2 hm2 heq
        have hb1 : bucket m1 ≤ -2 := (Finset.mem_filter.mp hm1).2
        have hb2 : bucket m2 ≤ -2 := (Finset.mem_filter.mp hm2).2
        have hbeq : bucket m1 = bucket m2 := by
          have : ((-bucket m1 - 1).toNat : ℤ) = ((-bucket m2 - 1).toNat : ℤ) := congrArg _ heq
          omega
        exact hbucket_inj (Finset.mem_filter.mp hm1).1 (Finset.mem_filter.mp hm2).1 hbeq
      have hrank_pos : ∀ m ∈ Sn, 1 ≤ rank m := fun m hm => by
        have := (Finset.mem_filter.mp hm).2; dsimp [rank]; omega
      have hsum_card : (Sn.image rank).card ≤ M := by
        calc (Sn.image rank).card ≤ Sn.card := Finset.card_image_le
          _ ≤ S.card := Finset.card_filter_le _ _
          _ = M := by simp [S]; omega
      calc ∑ m ∈ Sn, (1 : ℝ) / |d m|
          ≤ ∑ m ∈ Sn, (1 / δ) * ((1 : ℝ) / (rank m : ℝ)) := Finset.sum_le_sum fun m hm => by
            have hb : bucket m ≤ -2 := (Finset.mem_filter.mp hm).2
            have hd_ge : (rank m : ℝ) * δ ≤ -d m := by
              have hfl : d m / δ < (bucket m : ℝ) + 1 := Int.lt_floor_add_one _
              have hcast : (rank m : ℝ) = -((bucket m : ℝ) + 1) := by
                have : (rank m : ℤ) = -bucket m - 1 := by dsimp [rank]; omega
                have hR : (rank m : ℝ) = ((-bucket m - 1 : ℤ) : ℝ) := by exact_mod_cast this
                rw [hR]; push_cast; ring
              rw [hcast]
              have := (div_lt_iff₀ hδ_pos).mp hfl
              linarith
            have hr_pos : (0 : ℝ) < (rank m : ℝ) * δ :=
              mul_pos (by exact_mod_cast hrank_pos m hm) hδ_pos
            calc (1 : ℝ) / |d m| ≤ 1 / ((rank m : ℝ) * δ) :=
                  one_div_le_one_div_of_le hr_pos (hd_ge.trans (neg_le_abs _))
              _ = (1 / δ) * ((1 : ℝ) / (rank m : ℝ)) := by field_simp
        _ = (1 / δ) * ∑ m ∈ Sn, (1 : ℝ) / (rank m : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = (1 / δ) * ∑ r ∈ Sn.image rank, (1 : ℝ) / (r : ℝ) := by
            congr 1; exact (Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / (r : ℝ)) (g := rank) fun x hx y hy h => hrank_inj hx hy h).symm
        _ ≤ (1 / δ) * ∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (r : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_inv_subset_le_harmonic M hM _
              (fun r hr => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr; exact hrank_pos m hm) hsum_card
        _ ≤ (1 / δ) * (1 + Real.log (M : ℝ)) := by gcongr; exact harmonic_le_log M hM
    have hlog_le : Real.log (M : ℝ) ≤ (M : ℝ) ^ ε / ε := by
      have h1 : Real.log ((M : ℝ) ^ ε) ≤ (M : ℝ) ^ ε :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMR_pos ε)).trans (by linarith)
      rw [Real.log_rpow hMR_pos] at h1
      exact (le_div_iff₀' hε_pos).mpr h1
    have h1_le_Me : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hM) hε_pos.le
    have hδ0_inv : 1 / δ0 = (1 / min 1 c) * (2 : ℝ) ^ (1 + ε) * (M : ℝ) ^ (1 + ε) := by
      dsimp [δ0]
      have h2M_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by positivity
      have h1 : (((2 * M : ℕ) : ℝ) ^ (-(1 + ε)))⁻¹ = ((2 * M : ℕ) : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_neg h2M_pos.le, neg_neg]
      have h2 : ((2 * M : ℕ) : ℝ) ^ (1 + ε) = (2 : ℝ) ^ (1 + ε) * (M : ℝ) ^ (1 + ε) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hMR_pos.le]
      rw [one_div, mul_inv, h1, h2, ← one_div]; ring
    have hδ_inv : 1 / δ = 2 * (1 / δ0) := by dsimp [δ]; field_simp
    have hsum_d : ∑ m ∈ S, (1 : ℝ) / |d m| ≤
        (1 / min 1 c) * (2 : ℝ) ^ (1 + ε) * (M : ℝ) ^ (1 + ε) * (6 + 4 / ε) * (M : ℝ) ^ ε := by
      have hlog4 : 4 * Real.log (M : ℝ) ≤ (4 / ε) * (M : ℝ) ^ ε := by
        have h := mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 4)
        have heq : 4 * ((M : ℝ) ^ ε / ε) = (4 / ε) * (M : ℝ) ^ ε := by ring
        linarith
      calc ∑ m ∈ S, (1 : ℝ) / |d m|
          ≤ 2 / δ0 + (1 / δ) * (1 + Real.log (M : ℝ)) + (1 / δ) * (1 + Real.log (M : ℝ)) := by linarith
        _ = (1 / δ0) * (2 + 4 * (1 + Real.log (M : ℝ))) := by
            rw [show 2 / δ0 = 2 * (1 / δ0) by ring, hδ_inv]; ring
        _ ≤ (1 / δ0) * ((6 + 4 / ε) * (M : ℝ) ^ ε) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = (1 / min 1 c) * (2 : ℝ) ^ (1 + ε) * (M : ℝ) ^ (1 + ε) * (6 + 4 / ε) * (M : ℝ) ^ ε := by
            rw [hδ0_inv]; ring
    have hpow_comb : (M : ℝ) ^ (-s) * ((M : ℝ) ^ (1 + ε) * (M : ℝ) ^ ε) = (M : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hMR_pos, ← Real.rpow_add hMR_pos]; congr 1; dsimp [ε]; ring
    calc ∑ m ∈ S, f m
        ≤ ∑ m ∈ S, (Real.pi / 2) * (M : ℝ) ^ (-s) * ((1 : ℝ) / |d m|) := Finset.sum_le_sum fun m hm => by
          have hm_lb : M ≤ m := (Finset.mem_Ico.mp hm).1
          have hm1 : 1 ≤ m := le_trans hM hm_lb
          have hsin_lb : (2 / Real.pi) * |d m| ≤ |Real.sin (m : ℝ)| := hd_sin m
          have hdm_pos : 0 < |d m| := by
            by_contra h
            have hd0 : d m = 0 := abs_eq_zero.mp (le_antisymm (le_of_not_gt h) (abs_nonneg _))
            have hmeq : (m : ℝ) = (near m : ℝ) * Real.pi := by dsimp [d] at hd0; linarith
            have hne : near m ≠ 0 := by
              rintro h0; rw [h0, Int.cast_zero, zero_mul] at hmeq
              have : m = 0 := Nat.cast_eq_zero.mp hmeq
              omega
            refine irrational_pi ⟨(m : ℚ) / (near m : ℚ), ?_⟩
            have hR : (near m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
            push_cast; field_simp; linarith
          have hm_pow : (M : ℝ) ^ s ≤ (m : ℝ) ^ s :=
            Real.rpow_le_rpow hMR_pos.le (by exact_mod_cast hm_lb) (by linarith)
          calc f m = (1 : ℝ) / ((m : ℝ) ^ s * |Real.sin (m : ℝ)|) := rfl
            _ ≤ 1 / ((M : ℝ) ^ s * ((2 / Real.pi) * |d m|)) :=
                one_div_le_one_div_of_le
                  (mul_pos (Real.rpow_pos_of_pos hMR_pos s) (mul_pos (by positivity) hdm_pos))
                  (mul_le_mul hm_pow hsin_lb (by positivity) (by positivity))
            _ = (Real.pi / 2) * (M : ℝ) ^ (-s) * ((1 : ℝ) / |d m|) := by
                rw [Real.rpow_neg hMR_pos.le]; field_simp
      _ = (Real.pi / 2) * (M : ℝ) ^ (-s) * ∑ m ∈ S, (1 : ℝ) / |d m| := (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.pi / 2) * (M : ℝ) ^ (-s) *
            ((1 / min 1 c) * (2 : ℝ) ^ (1 + ε) * (M : ℝ) ^ (1 + ε) * (6 + 4 / ε) * (M : ℝ) ^ ε) := by
          gcongr
      _ = Cconst * ((M : ℝ) ^ (-s) * ((M : ℝ) ^ (1 + ε) * (M : ℝ) ^ ε)) := by dsimp [Cconst]; ring
      _ = Cconst * (M : ℝ) ^ (-ε) := by rw [hpow_comb]
  let ρ : ℝ := (2 : ℝ) ^ (-ε)
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine summable_of_sum_range_le (c := Cconst / (1 - ρ)) (fun m => by dsimp [f]; positivity) ?_
  intro N
  have hsub : (Finset.range N).image (· + 1) ⊆ Finset.Ico 1 (2 ^ N) := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    have hkN : k < N := Finset.mem_range.mp hk
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum_eq : ∑ k ∈ Finset.range N, f (k + 1) = ∑ m ∈ (Finset.range N).image (· + 1), f m :=
    (Finset.sum_image (f := f) fun a _ b _ h => by omega).symm
  have hdyadic : ∀ K : ℕ, ∑ m ∈ Finset.Ico 1 (2 ^ K), f m =
      ∑ j ∈ Finset.range K, ∑ m ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), f m := fun K => by
    induction K with
    | zero => simp
    | succ n ih =>
      have hsp : Finset.Ico 1 (2 ^ (n + 1)) = Finset.Ico 1 (2 ^ n) ∪ Finset.Ico (2 ^ n) (2 * 2 ^ n) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_union]
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      have hdisj : Disjoint (Finset.Ico 1 (2 ^ n)) (Finset.Ico (2 ^ n) (2 * 2 ^ n)) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
  calc ∑ k ∈ Finset.range N, f (k + 1)
      = ∑ m ∈ (Finset.range N).image (· + 1), f m := hsum_eq
    _ ≤ ∑ m ∈ Finset.Ico 1 (2 ^ N), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [f]; positivity)
    _ = ∑ j ∈ Finset.range N, ∑ m ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), f m := hdyadic N
    _ ≤ ∑ j ∈ Finset.range N, Cconst * ρ ^ j := Finset.sum_le_sum fun j _ => by
        have hb := hblock (2 ^ j) (Nat.one_le_pow j 2 (by norm_num))
        have hpow_eq : ((2 ^ j : ℕ) : ℝ) ^ (-ε) = ρ ^ j := by
          dsimp [ρ]
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rwa [hpow_eq] at hb
    _ = Cconst * ∑ j ∈ Finset.range N, ρ ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ Cconst * (1 - ρ)⁻¹ := by
        gcongr
        have := (summable_geometric_of_lt_one hρ_nn hρ_lt1).sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
        rwa [tsum_geometric_of_lt_one hρ_nn hρ_lt1] at this
    _ = Cconst / (1 - ρ) := (div_eq_mul_inv _ _).symm

private lemma dirichlet_approx_alpha (q0 : ℕ) :
    ∃ p q : ℕ, q0 < q ∧ 1 ≤ q ∧ Nat.Coprime p q ∧
      |1 / (2 * Real.pi) - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
  let α : ℝ := 1 / (2 * Real.pi)
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 / 6 := by
    dsimp [α]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hα_irr : Irrational α := by
    intro ⟨r, hr⟩
    refine irrational_pi ⟨(2 * r)⁻¹, ?_⟩
    have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; linarith
    have hrR : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr_ne
    dsimp [α] at hr
    push_cast; field_simp at hr ⊢; linarith
  have hδ0_ex : ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ q0 → ∀ m : ℤ, δ0 ≤ |(k : ℝ) * α - m| := by
    by_cases hq0 : q0 = 0
    · exact ⟨1, one_pos, fun k hk1 hkq => by omega⟩
    · let g : ℕ → ℝ := fun k => |(k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)|
      have hne : (Finset.Icc 1 q0).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image (Finset.Icc 1 q0) g hne
      have hg_pos : 0 < g k0 := by
        have hk1 : 1 ≤ k0 := (Finset.mem_Icc.mp hk0_mem).1
        refine abs_pos.mpr fun h => ?_
        have hk0R : (k0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine hα_irr ⟨(round ((k0 : ℝ) * α) : ℚ) / (k0 : ℚ), ?_⟩
        push_cast; field_simp; linarith
      refine ⟨g k0, hg_pos, fun k hk1 hkq m => ?_⟩
      exact (hk0_min k (Finset.mem_Icc.mpr ⟨hk1, hkq⟩)).trans (round_le ((k : ℝ) * α) m)
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hδ0_ex
  let Q : ℕ := max 6 (Nat.ceil (1 / δ0) + 1)
  have hQ_ge6 : 6 ≤ Q := le_max_left _ _
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQ_inv_lt : 1 / (Q : ℝ) < δ0 := by
    have : 1 / δ0 < (Q : ℝ) := by
      have h1 : 1 / δ0 ≤ Nat.ceil (1 / δ0) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / δ0) + 1 : ℕ) ≤ Q := le_max_right _ _
      have h2R : (Nat.ceil (1 / δ0) : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast h2
      linarith
    exact (one_div_lt hQ_pos hδ0_pos).mpr this
  let box : Fin (Q + 1) → Fin Q := fun k =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((k.val : ℝ) * α)), by
      have hnn : 0 ≤ (Q : ℝ) * Int.fract ((k.val : ℝ) * α) :=
        mul_nonneg hQ_pos.le (Int.fract_nonneg _)
      exact (Nat.floor_lt hnn).mpr (by
        have hlt := Int.fract_lt_one ((k.val : ℝ) * α)
        calc (Q : ℝ) * Int.fract ((k.val : ℝ) * α) < (Q : ℝ) * 1 := mul_lt_mul_of_pos_left hlt hQ_pos
          _ = (Q : ℝ) := mul_one _)⟩
  obtain ⟨i, j, hne, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hne.symm hbox_eq.symm (by have := Fin.val_ne_of_ne hne; omega)
  have hfl_eq : Nat.floor ((Q : ℝ) * Int.fract ((i.val : ℝ) * α)) =
      Nat.floor ((Q : ℝ) * Int.fract ((j.val : ℝ) * α)) := congrArg Fin.val hbox_eq
  have hfi : (Nat.floor ((Q : ℝ) * Int.fract ((i.val : ℝ) * α)) : ℝ) ≤ (Q : ℝ) * Int.fract ((i.val : ℝ) * α) ∧
      (Q : ℝ) * Int.fract ((i.val : ℝ) * α) < (Nat.floor ((Q : ℝ) * Int.fract ((i.val : ℝ) * α)) : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have hfj : (Nat.floor ((Q : ℝ) * Int.fract ((j.val : ℝ) * α)) : ℝ) ≤ (Q : ℝ) * Int.fract ((j.val : ℝ) * α) ∧
      (Q : ℝ) * Int.fract ((j.val : ℝ) * α) < (Nat.floor ((Q : ℝ) * Int.fract ((j.val : ℝ) * α)) : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  rw [hfl_eq] at hfi
  let q1 : ℕ := j.val - i.val
  let p1 : ℤ := ⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋
  have hq1_pos : 1 ≤ q1 := by omega
  have hq1_le : q1 ≤ Q := by omega
  have hdiff_lt : |(q1 : ℝ) * α - (p1 : ℝ)| < 1 / (Q : ℝ) := by
    have heq : (q1 : ℝ) * α - (p1 : ℝ) = Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) := by
      simp only [Int.fract, q1, p1]; rw [Nat.cast_sub hij.le]; push_cast; ring
    rw [heq]
    have h1 : |(Q : ℝ) * (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α))| < 1 :=
      abs_lt.mpr ⟨by linarith [hfi.2, hfj.1], by linarith [hfi.1, hfj.2]⟩
    rw [abs_mul, abs_of_pos hQ_pos] at h1
    exact (lt_div_iff₀' hQ_pos).mpr h1
  have hp1_nn : 0 ≤ p1 := by
    have hq1R : (0 : ℝ) ≤ (q1 : ℝ) := Nat.cast_nonneg q1
    have hQ6 : 1 / (Q : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hQ_ge6)
    have hlt2 : (q1 : ℝ) * α - (p1 : ℝ) < 1 / 6 := lt_of_lt_of_le (abs_lt.mp hdiff_lt).2 hQ6
    have hp1_gt : (-1 : ℝ) < (p1 : ℝ) := by
      have : (0 : ℝ) ≤ (q1 : ℝ) * α := mul_nonneg hq1R hα_pos.le
      linarith
    have : (-1 : ℤ) < p1 := by exact_mod_cast hp1_gt
    omega
  let p1N : ℕ := p1.toNat
  have hp1_eq : (p1N : ℝ) = (p1 : ℝ) := by
    have : (p1N : ℤ) = p1 := Int.toNat_of_nonneg hp1_nn
    exact_mod_cast this
  let g : ℕ := Nat.gcd p1N q1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p1N (by omega)
  let p : ℕ := p1N / g
  let q : ℕ := q1 / g
  have hgp : g * p = p1N := Nat.mul_div_cancel' (Nat.gcd_dvd_left p1N q1)
  have hgq : g * q = q1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p1N q1)
  have hq_pos : 1 ≤ q := Nat.pos_of_mul_pos_left (by rw [hgq]; omega)
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have happrox : |(q : ℝ) * α - (p : ℝ)| < 1 / (Q : ℝ) := by
    have hmul : (g : ℝ) * |(q : ℝ) * α - (p : ℝ)| = |(q1 : ℝ) * α - (p1 : ℝ)| := by
      have hgR_pos : (0 : ℝ) < g := by exact_mod_cast hg_pos
      rw [← abs_of_pos hgR_pos, ← abs_mul]; congr 1
      have hgpR : (g : ℝ) * (p : ℝ) = (p1 : ℝ) := by rw [← hp1_eq]; exact_mod_cast hgp
      have hgqR : (g : ℝ) * (q : ℝ) = (q1 : ℝ) := by exact_mod_cast hgq
      calc (g : ℝ) * ((q : ℝ) * α - (p : ℝ)) = ((g : ℝ) * (q : ℝ)) * α - (g : ℝ) * (p : ℝ) := by ring
        _ = (q1 : ℝ) * α - (p1 : ℝ) := by rw [hgqR, hgpR]
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg_pos
    have hle : |(q : ℝ) * α - (p : ℝ)| ≤ (g : ℝ) * |(q : ℝ) * α - (p : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) hg1
    linarith
  have hq_gt : q0 < q := by
    by_contra hle; push Not at hle
    have hge := hδ0 q hq_pos hle (p : ℤ); push_cast at hge; linarith
  refine ⟨p, q, hq_gt, hq_pos, hcop, ?_⟩
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq_le_Q : (q : ℝ) ≤ Q := by exact_mod_cast (Nat.div_le_self q1 g).trans hq1_le
  calc |α - (p : ℝ) / (q : ℝ)|
      = |(q : ℝ) * α - (p : ℝ)| / (q : ℝ) := by
        rw [show α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) by field_simp [hqR_pos.ne'], abs_div, abs_of_pos hqR_pos]
    _ < (1 / (Q : ℝ)) / (q : ℝ) := by gcongr
    _ ≤ (1 / (q : ℝ)) / (q : ℝ) := by gcongr
    _ = 1 / (q : ℝ) ^ 2 := by ring

private lemma mo409550_of_pi_exp
    (hpi : ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) :
    ∀ a : ℝ, 0 < a → a < 1 →
      (Summable (OMA.S_mo_409550.term a) ↔ (1 / 2 : ℝ) < a) := by
  intro a ha_pos ha_lt1
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hterm_nn : ∀ n : ℕ, 0 ≤ OMA.S_mo_409550.term a n := by
    intro n; dsimp [OMA.S_mo_409550.term]
    exact div_nonneg (pow_nonneg (by linarith [Real.neg_one_le_sin ((n : ℝ) + 1)]) _) (by positivity)
  constructor
  · intro hsum
    by_contra hnot; push Not at hnot
    let target : ℝ := 1 / (6 * Real.pi * (2 : ℝ) ^ a)
    have htarget_pos : 0 < target := by dsimp [target]; positivity
    have hcauchy : ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
        ∑ k ∈ Finset.Ico N M, OMA.S_mo_409550.term a k < target := by
      have htend : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, OMA.S_mo_409550.term a k)
          Filter.atTop (nhds (∑' k, OMA.S_mo_409550.term a k)) := hsum.hasSum.tendsto_sum_nat
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (target / 2) (half_pos htarget_pos)
      refine ⟨N, fun M hNM => ?_⟩
      have h1 := hN N le_rfl
      have h2 := hN M hNM
      rw [Real.dist_eq] at h1 h2
      have hsub_eq : ∑ k ∈ Finset.Ico N M, OMA.S_mo_409550.term a k =
          (∑ k ∈ Finset.range M, OMA.S_mo_409550.term a k) -
          (∑ k ∈ Finset.range N, OMA.S_mo_409550.term a k) := by
        linarith [Finset.sum_range_add_sum_Ico (OMA.S_mo_409550.term a) hNM]
      rw [hsub_eq]; linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
    obtain ⟨N, hN⟩ := hcauchy
    obtain ⟨p, q, hq_gt, hq_pos, hcop, happrox⟩ := dirichlet_approx_alpha (max (N + 1) 1024)
    have hq_geN : N + 1 ≤ q := le_trans (le_max_left _ _) hq_gt.le
    have hq_ge1024 : 1024 ≤ q := le_trans (le_max_right _ _) hq_gt.le
    have hqR_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqR_pos
    have hqq : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hqR_pos.le
    have hsq_ge32 : (32 : ℝ) ≤ Real.sqrt q := by
      have : (32 : ℝ) = Real.sqrt 1024 := by
        rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq_ge1024)
    have hsq_le_q : Real.sqrt q ≤ (q : ℝ) := by
      have h1 : Real.sqrt q ≤ Real.sqrt ((q : ℝ) * (q : ℝ)) := by
        apply Real.sqrt_le_sqrt
        exact le_mul_of_one_le_left hqR_pos.le (by exact_mod_cast hq_pos)
      rwa [Real.sqrt_mul_self hqR_pos.le] at h1
    let rad : ℝ := Real.sqrt q / (4 * Real.pi)
    have hrad_pos : 0 < rad := by dsimp [rad]; positivity
    have hrad_lt : rad < (q : ℝ) / 4 := by
      dsimp [rad]
      have : Real.sqrt q / (4 * Real.pi) < Real.sqrt q / 4 := by gcongr; linarith
      linarith
    let lo : ℕ := Nat.ceil ((q : ℝ) / 4 - rad)
    let hi : ℕ := Nat.floor ((q : ℝ) / 4 + rad)
    let goodR : Finset ℕ := Finset.Icc lo hi
    have hlo_nn : 0 ≤ (q : ℝ) / 4 - rad := by linarith
    have hhi_lt_q : hi < q := by
      apply (Nat.floor_lt (by linarith)).mpr
      linarith
    have hgoodR_card : rad ≤ (goodR.card : ℝ) := by
      have hlo_le : (lo : ℝ) ≤ (q : ℝ) / 4 - rad + 1 := (Nat.ceil_lt_add_one hlo_nn).le
      have hhi_ge : (q : ℝ) / 4 + rad - 1 ≤ (hi : ℝ) := by
        linarith [Nat.lt_floor_add_one ((q : ℝ) / 4 + rad)]
      have hrad_ge2 : (2 : ℝ) ≤ rad := by
        dsimp [rad]; rw [le_div_iff₀ (by positivity)]; linarith
      have hlo_le_hi : lo ≤ hi := by exact_mod_cast (show (lo : ℝ) ≤ hi by linarith)
      have hcard_eq : (goodR.card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
        have hc : goodR.card = hi + 1 - lo := by simp [goodR]
        rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have hgoodR_mem : ∀ r ∈ goodR, r < q ∧
        |(r : ℝ) / (q : ℝ) - 1 / 4| ≤ 1 / (4 * Real.pi * Real.sqrt q) := by
      intro r hr
      have hr_lo : lo ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_hi : r ≤ hi := (Finset.mem_Icc.mp hr).2
      refine ⟨lt_of_le_of_lt hr_hi hhi_lt_q, ?_⟩
      have h1 : (q : ℝ) / 4 - rad ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr_lo)
      have h2 : (r : ℝ) ≤ (q : ℝ) / 4 + rad :=
        (by exact_mod_cast hr_hi : (r : ℝ) ≤ hi).trans (Nat.floor_le (by linarith))
      have heq : rad / (q : ℝ) = 1 / (4 * Real.pi * Real.sqrt q) := by
        dsimp [rad]; field_simp; linarith
      rw [abs_le]
      constructor
      · have hd := (div_le_div_iff_of_pos_right hqR_pos).mpr h1
        have hsub : ((q : ℝ) / 4 - rad) / (q : ℝ) = 1 / 4 - 1 / (4 * Real.pi * Real.sqrt q) := by
          rw [sub_div, heq]; congr 1; field_simp
        linarith
      · have hd := (div_le_div_iff_of_pos_right hqR_pos).mpr h2
        have hadd : ((q : ℝ) / 4 + rad) / (q : ℝ) = 1 / 4 + 1 / (4 * Real.pi * Real.sqrt q) := by
          rw [add_div, heq]; congr 1; field_simp
        linarith
    let S : Finset ℕ := (Finset.Ico q (2 * q)).filter (fun n => (n * p) % q ∈ goodR)
    have hS_card : S.card = goodR.card := by
      have hbij : S.image (fun n => (n * p) % q) = goodR := by
        ext r; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨n, ⟨_, hr⟩, rfl⟩; exact hr
        · intro hr
          have hr_lt : r < q := (hgoodR_mem r hr).1
          let _ : NeZero q := ⟨by omega⟩
          have hp_unit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
          let invP : ZMod q := ↑(hp_unit.unit⁻¹)
          let n0 : ℕ := ((r : ZMod q) * invP).val
          let n : ℕ := q + n0
          have hmod_val : (n * p) % q = r := by
            have hmod : ((n * p : ℕ) : ZMod q) = (r : ZMod q) := by
              push_cast [n, n0]
              simp only [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, mul_assoc, invP]
              have h1 : (↑(hp_unit.unit⁻¹) : ZMod q) * (p : ZMod q) = 1 := by
                simp
              rw [h1, mul_one]
            have hval := congrArg ZMod.val hmod
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt] at hval
          exact ⟨n, ⟨⟨by omega, by have := ZMod.val_lt ((r : ZMod q) * invP); omega⟩, by rwa [hmod_val]⟩, hmod_val⟩
      have hinj : Set.InjOn (fun n => (n * p) % q) (S : Set ℕ) := by
        intro n1 hn1 n2 hn2 heq
        have h1 : q ≤ n1 ∧ n1 < 2 * q := Finset.mem_Ico.mp (Finset.mem_filter.mp hn1).1
        have h2 : q ≤ n2 ∧ n2 < 2 * q := Finset.mem_Ico.mp (Finset.mem_filter.mp hn2).1
        let _ : NeZero q := ⟨by omega⟩
        have hmod : ((n1 * p : ℕ) : ZMod q) = ((n2 * p : ℕ) : ZMod q) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq
        have hp_unit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
        have hnm : (n1 : ZMod q) = (n2 : ZMod q) := by
          push_cast at hmod
          have := congrArg (· * (↑(hp_unit.unit⁻¹) : ZMod q)) hmod
          have hu : (p : ZMod q) * (↑(hp_unit.unit⁻¹) : ZMod q) = 1 := by
            simp
          simpa [mul_assoc, hu] using this
        have hval : n1 % q = n2 % q := by simpa [ZMod.val_natCast] using congrArg ZMod.val hnm
        have hm1 : n1 % q = n1 - q := by
          have h := Nat.add_mod_left q (n1 - q)
          rw [show q + (n1 - q) = n1 by omega] at h
          rwa [Nat.mod_eq_of_lt (show n1 - q < q by omega)] at h
        have hm2 : n2 % q = n2 - q := by
          have h := Nat.add_mod_left q (n2 - q)
          rw [show q + (n2 - q) = n2 by omega] at h
          rwa [Nat.mod_eq_of_lt (show n2 - q < q by omega)] at h
        omega
      rw [← hbij, Finset.card_image_of_injOn hinj]
    have hterm_lb : ∀ n ∈ S, (2 : ℝ) / (3 * (2 * (q : ℝ)) ^ a) ≤ OMA.S_mo_409550.term a (n - 1) := by
      intro n hn
      have hnb : q ≤ n ∧ n < 2 * q := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hr : (n * p) % q ∈ goodR := (Finset.mem_filter.mp hn).2
      have hrb := (hgoodR_mem _ hr).2
      let t : ℕ := (n * p) / q
      let r : ℕ := (n * p) % q
      have hdiv_eq : n * p = q * t + r := (Nat.div_add_mod (n * p) q).symm
      let θ : ℝ := (n : ℝ) - Real.pi / 2 - 2 * Real.pi * (t : ℝ)
      have hθ_le : |θ| ≤ 1 / Real.sqrt q := by
        have hdivR : (n : ℝ) * (p : ℝ) = (q : ℝ) * (t : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_eq
        have h1 : θ = 2 * Real.pi * ((n : ℝ) * (1 / (2 * Real.pi) - (p : ℝ) / (q : ℝ)) +
            ((r : ℝ) / (q : ℝ) - 1 / 4)) := by
          dsimp [θ]
          field_simp [hpi_pos.ne', hqR_pos.ne']
          have hmul : 8 * Real.pi * ((n : ℝ) * (p : ℝ)) = 8 * Real.pi * ((q : ℝ) * (t : ℝ) + (r : ℝ)) := by rw [hdivR]
          ring_nf at hmul ⊢; linarith
        rw [h1, abs_mul, abs_of_pos (by positivity)]
        have htri : |(n : ℝ) * (1 / (2 * Real.pi) - (p : ℝ) / (q : ℝ)) + ((r : ℝ) / (q : ℝ) - 1 / 4)| ≤
            2 / (q : ℝ) + 1 / (4 * Real.pi * Real.sqrt q) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ hrb)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          calc (n : ℝ) * |1 / (2 * Real.pi) - (p : ℝ) / (q : ℝ)|
              ≤ (2 * (q : ℝ)) * (1 / (q : ℝ) ^ 2) :=
                mul_le_mul (by exact_mod_cast hnb.2.le) happrox.le (abs_nonneg _) (by positivity)
            _ = 2 / (q : ℝ) := by field_simp
        have hpart : 4 * Real.pi / (q : ℝ) ≤ 1 / (2 * Real.sqrt q) := by
          rw [div_le_div_iff₀ hqR_pos (mul_pos (by norm_num) hsq_pos)]
          have h8 : 8 * Real.pi ≤ Real.sqrt q := by linarith
          have hmul : 8 * Real.pi * Real.sqrt q ≤ Real.sqrt q * Real.sqrt q :=
            mul_le_mul_of_nonneg_right h8 hsq_pos.le
          linarith [hqq]
        calc 2 * Real.pi * |(n : ℝ) * (1 / (2 * Real.pi) - (p : ℝ) / (q : ℝ)) + ((r : ℝ) / (q : ℝ) - 1 / 4)|
            ≤ 2 * Real.pi * (2 / (q : ℝ) + 1 / (4 * Real.pi * Real.sqrt q)) := by gcongr
          _ = 4 * Real.pi / (q : ℝ) + 1 / (2 * Real.sqrt q) := by field_simp; ring
          _ ≤ 1 / (2 * Real.sqrt q) + 1 / (2 * Real.sqrt q) := by gcongr
          _ = 1 / Real.sqrt q := by ring
      have hsin_ge : 1 - 1 / (2 * (q : ℝ)) ≤ Real.sin (n : ℝ) := by
        have hsin_eq : Real.sin (n : ℝ) = Real.cos θ := by
          have : (n : ℝ) = (θ + Real.pi / 2) + (t : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
          rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two]
        rw [hsin_eq]
        have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
        have hsq : θ ^ 2 ≤ 1 / (q : ℝ) := by
          have h1 : |θ| ^ 2 ≤ (1 / Real.sqrt q) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg θ) hθ_le 2
          rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hqR_pos.le] at h1
          exact h1
        have hsq2 : θ ^ 2 / 2 ≤ 1 / (2 * (q : ℝ)) := by
          calc θ ^ 2 / 2 ≤ (1 / (q : ℝ)) / 2 := div_le_div_of_nonneg_right hsq (by norm_num)
            _ = 1 / (2 * (q : ℝ)) := by ring
        linarith
      have hr_ge : 1 - 1 / (6 * (q : ℝ)) ≤ (2 + Real.sin (n : ℝ)) / 3 := by
        have h3 : (2 + (1 - 1 / (2 * (q : ℝ)))) / 3 = 1 - 1 / (6 * (q : ℝ)) := by field_simp; ring
        linarith
      have hr_pow : (2 : ℝ) / 3 ≤ ((2 + Real.sin (n : ℝ)) / 3) ^ n := by
        have hq6_pos : 0 < 1 / (6 * (q : ℝ)) := by positivity
        have hq6_le1 : 1 / (6 * (q : ℝ)) ≤ 1 := by
          rw [div_le_one (mul_pos (by norm_num) hqR_pos)]
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
          linarith
        have hbase_nn : 0 ≤ 1 - 1 / (6 * (q : ℝ)) := by linarith
        have hbern : 1 + ((2 * q : ℕ) : ℝ) * (-(1 / (6 * (q : ℝ)))) ≤ (1 + (-(1 / (6 * (q : ℝ))))) ^ (2 * q) :=
          one_add_mul_le_pow (by linarith) (2 * q)
        rw [show 1 + -(1 / (6 * (q : ℝ))) = 1 - 1 / (6 * (q : ℝ)) by ring] at hbern
        have h23 : 1 + ((2 * q : ℕ) : ℝ) * (-(1 / (6 * (q : ℝ)))) = 2 / 3 := by
          push_cast; field_simp; ring
        rw [h23] at hbern
        have hmono : (1 - 1 / (6 * (q : ℝ))) ^ (2 * q) ≤ (1 - 1 / (6 * (q : ℝ))) ^ n :=
          pow_le_pow_of_le_one hbase_nn (by linarith) hnb.2.le
        have hpow_mono : (1 - 1 / (6 * (q : ℝ))) ^ n ≤ ((2 + Real.sin (n : ℝ)) / 3) ^ n :=
          pow_le_pow_left₀ hbase_nn hr_ge n
        linarith
      have hn_eq : (n - 1) + 1 = n := by omega
      have hnR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_eq
      have hterm_eq : OMA.S_mo_409550.term a (n - 1) =
          ((2 + Real.sin (n : ℝ)) / 3) ^ n / (n : ℝ) ^ a := by
        dsimp [OMA.S_mo_409550.term]
        rw [hn_eq, hnR, div_pow, div_div]
      rw [hterm_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_pow : (n : ℝ) ^ a ≤ (2 * (q : ℝ)) ^ a :=
        Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnb.2.le) ha_pos.le
      calc (2 : ℝ) / (3 * (2 * (q : ℝ)) ^ a)
          = (2 / 3) / (2 * (q : ℝ)) ^ a := by ring
        _ ≤ ((2 + Real.sin (n : ℝ)) / 3) ^ n / (n : ℝ) ^ a :=
            div_le_div₀ (by positivity) hr_pow (Real.rpow_pos_of_pos hn_pos a) hn_pow
    have hsum_lb : target ≤ ∑ n ∈ S, OMA.S_mo_409550.term a (n - 1) := by
      have hq_pow : (1 : ℝ) ≤ (q : ℝ) ^ ((1 / 2 : ℝ) - a) :=
        Real.one_le_rpow (by exact_mod_cast hq_pos) (by linarith)
      have h2q_split : (2 * (q : ℝ)) ^ a = (2 : ℝ) ^ a * (q : ℝ) ^ a :=
        Real.mul_rpow (by norm_num) hqR_pos.le
      have hsq_eq : Real.sqrt q = (q : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow q
      calc target = 1 / (6 * Real.pi * (2 : ℝ) ^ a) := rfl
        _ ≤ (q : ℝ) ^ ((1 / 2 : ℝ) - a) / (6 * Real.pi * (2 : ℝ) ^ a) := by gcongr
        _ = rad * (2 / (3 * (2 * (q : ℝ)) ^ a)) := by
            dsimp [rad]; rw [h2q_split, hsq_eq, Real.rpow_sub hqR_pos]; field_simp; ring
        _ ≤ (S.card : ℝ) * (2 / (3 * (2 * (q : ℝ)) ^ a)) := by
            gcongr; rw [hS_card]; exact hgoodR_card
        _ = ∑ _n ∈ S, (2 : ℝ) / (3 * (2 * (q : ℝ)) ^ a) := by simp
        _ ≤ ∑ n ∈ S, OMA.S_mo_409550.term a (n - 1) := Finset.sum_le_sum hterm_lb
    have hsub_ico : S.image (· - 1) ⊆ Finset.Ico N (2 * q) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hnb := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsum_eq_img : ∑ n ∈ S, OMA.S_mo_409550.term a (n - 1) =
        ∑ k ∈ S.image (· - 1), OMA.S_mo_409550.term a k :=
      (Finset.sum_image (f := OMA.S_mo_409550.term a) fun n1 hn1 n2 hn2 h => by
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn1).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn2).1).1
        omega).symm
    have hsum_ub : ∑ n ∈ S, OMA.S_mo_409550.term a (n - 1) < target := by
      calc ∑ n ∈ S, OMA.S_mo_409550.term a (n - 1)
          = ∑ k ∈ S.image (· - 1), OMA.S_mo_409550.term a k := hsum_eq_img
        _ ≤ ∑ k ∈ Finset.Ico N (2 * q), OMA.S_mo_409550.term a k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun k _ _ => hterm_nn k)
        _ < target := hN (2 * q) (by omega)
    linarith
  · intro ha_gt
    let s : ℝ := a + 1 / 2
    have hs_gt1 : 1 < s := by dsimp [s]; linarith
    have hGs := summable_inv_pow_abs_sin hpi s hs_gt1
    have hsub : Summable (fun n : ℕ =>
        (1 : ℝ) / (((2 * n + 2 : ℕ) : ℝ) ^ s * |Real.sin ((2 * n + 2 : ℕ) : ℝ)|)) := by
      have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := by
        intro x y h; dsimp at h; omega
      have hcomp := hGs.comp_injective hinj
      exact hcomp.congr fun n => by rfl
    have hbound_sum := hsub.mul_left ((2 : ℝ) ^ (s + 1) * Real.sqrt 3)
    refine Summable.of_nonneg_of_le hterm_nn (fun n => ?_) hbound_sum
    let m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    let r : ℝ := (2 + Real.sin (m : ℝ)) / 3
    have hr_nn : 0 ≤ r := by dsimp [r]; linarith [Real.neg_one_le_sin (m : ℝ)]
    have hcos_pos : 0 < |Real.cos (m : ℝ)| := abs_cos_pos_of_pos_nat
    have hsin2_pos : 0 < |Real.sin ((2 * m : ℕ) : ℝ)| := abs_sin_pos_of_pos_nat (by omega)
    have hcos_sq : Real.cos (m : ℝ) ^ 2 ≤ 2 * (1 - Real.sin (m : ℝ)) := by
      have h1 : Real.cos (m : ℝ) ^ 2 = (1 - Real.sin (m : ℝ)) * (1 + Real.sin (m : ℝ)) := by
        nlinarith [Real.sin_sq_add_cos_sq (m : ℝ)]
      rw [h1]; nlinarith [Real.sin_le_one (m : ℝ)]
    have hr_le : r ≤ Real.exp (-(Real.cos (m : ℝ) ^ 2 / 6)) :=
      (show r ≤ -(Real.cos (m : ℝ) ^ 2 / 6) + 1 by dsimp [r]; linarith).trans (Real.add_one_le_exp _)
    have hr_pow_sq : (r ^ m) ^ 2 ≤ 3 / ((m : ℝ) * Real.cos (m : ℝ) ^ 2) := by
      rw [show (r ^ m) ^ 2 = r ^ (2 * m) by rw [← pow_mul, mul_comm]]
      have h2 : r ^ (2 * m) ≤ (Real.exp (-(Real.cos (m : ℝ) ^ 2 / 6))) ^ (2 * m) :=
        pow_le_pow_left₀ hr_nn hr_le (2 * m)
      rw [← Real.exp_nat_mul] at h2
      have hexp_eq : ((2 * m : ℕ) : ℝ) * -(Real.cos (m : ℝ) ^ 2 / 6) =
          -((m : ℝ) * Real.cos (m : ℝ) ^ 2 / 3) := by push_cast; ring
      rw [hexp_eq, Real.exp_neg] at h2
      have hcos2_pos : 0 < Real.cos (m : ℝ) ^ 2 := by
        have := sq_pos_of_pos hcos_pos; rwa [sq_abs] at this
      have ht_pos : 0 < (m : ℝ) * Real.cos (m : ℝ) ^ 2 / 3 := by positivity
      have ht_le : (m : ℝ) * Real.cos (m : ℝ) ^ 2 / 3 ≤ Real.exp ((m : ℝ) * Real.cos (m : ℝ) ^ 2 / 3) := by
        linarith [Real.add_one_le_exp ((m : ℝ) * Real.cos (m : ℝ) ^ 2 / 3)]
      calc r ^ (2 * m) ≤ (Real.exp ((m : ℝ) * Real.cos (m : ℝ) ^ 2 / 3))⁻¹ := h2
        _ ≤ ((m : ℝ) * Real.cos (m : ℝ) ^ 2 / 3)⁻¹ := inv_anti₀ ht_pos ht_le
        _ = 3 / ((m : ℝ) * Real.cos (m : ℝ) ^ 2) := by field_simp
    have hr_pow : r ^ m ≤ Real.sqrt 3 / (Real.sqrt m * |Real.cos (m : ℝ)|) := by
      have hsq_eq : (Real.sqrt 3 / (Real.sqrt m * |Real.cos (m : ℝ)|)) ^ 2 =
          3 / ((m : ℝ) * Real.cos (m : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hm_pos.le, sq_abs]
      rw [← hsq_eq] at hr_pow_sq
      nlinarith [show 0 ≤ r ^ m by positivity, show 0 ≤ Real.sqrt 3 / (Real.sqrt m * |Real.cos (m : ℝ)|) by positivity]
    have hcos_inv : 1 / |Real.cos (m : ℝ)| ≤ 2 / |Real.sin ((2 * m : ℕ) : ℝ)| := by
      have hdup : |Real.sin ((2 * m : ℕ) : ℝ)| = 2 * |Real.sin (m : ℝ)| * |Real.cos (m : ℝ)| := by
        rw [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring,
            Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_le_div_iff₀ hcos_pos hsin2_pos, hdup, one_mul]
      nlinarith [Real.abs_sin_le_one (m : ℝ)]
    have hterm_eq : OMA.S_mo_409550.term a n = r ^ m / (m : ℝ) ^ a := by
      dsimp [OMA.S_mo_409550.term, r, m]
      rw [div_pow, div_div, Nat.cast_add, Nat.cast_one]
    rw [hterm_eq]
    have hpow_comb : Real.sqrt m * (m : ℝ) ^ a = (m : ℝ) ^ s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; congr 1; dsimp [s]; ring
    have h2m_eq : ((2 * n + 2 : ℕ) : ℝ) ^ s = (2 : ℝ) ^ s * (m : ℝ) ^ s := by
      rw [show ((2 * n + 2 : ℕ) : ℝ) = 2 * (m : ℝ) by dsimp [m]; push_cast; ring,
          Real.mul_rpow (by norm_num) hm_pos.le]
    have hsin_eq : |Real.sin ((2 * m : ℕ) : ℝ)| = |Real.sin ((2 * n + 2 : ℕ) : ℝ)| := by
      rw [show 2 * m = 2 * n + 2 by dsimp [m]; omega]
    calc r ^ m / (m : ℝ) ^ a
        ≤ (Real.sqrt 3 / (Real.sqrt m * |Real.cos (m : ℝ)|)) / (m : ℝ) ^ a := by gcongr
      _ = (Real.sqrt 3 / (m : ℝ) ^ s) * (1 / |Real.cos (m : ℝ)|) := by
          rw [← hpow_comb]; ring
      _ ≤ (Real.sqrt 3 / (m : ℝ) ^ s) * (2 / |Real.sin ((2 * m : ℕ) : ℝ)|) := by gcongr
      _ = (2 : ℝ) ^ (s + 1) * Real.sqrt 3 *
            (1 / (((2 * n + 2 : ℕ) : ℝ) ^ s * |Real.sin ((2 * n + 2 : ℕ) : ℝ)|)) := by
          rw [h2m_eq, hsin_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          field_simp

theorem main : H1 → H2 → type_of% @OMA.S_mo_409550.main := by
  intro h1 h2
  exact mo409550_of_pi_exp (pi_exp (excl h1 h2))

end OMA.R_mo_409550_R2
