import OMAStatements.S_arxiv_2208_13356
import Mathlib

-- Reduction arxiv-2208.13356.R3 of arXiv:2208.13356 (Convergence of the Flint-Hills series)
-- Adapted from mo-83550.R3 (FlintCooksonHills.flint_hills_series_converges.R2, credit: @mucoucah)
-- and OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0.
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

namespace OMA.R_arxiv_2208_13356_R3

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


private lemma abs_sin_sub_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x - (k : ℝ) * Real.pi)| = |Real.sin x| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x - ((n : ℝ) + 1) * Real.pi = (x - (n : ℝ) * Real.pi) - Real.pi by ring,
        Real.sin_sub_pi, abs_neg, ih]
  | pred n ih =>
    push_cast at ih ⊢
    rw [show x - (-(n : ℝ) - 1) * Real.pi = (x - (-(n : ℝ)) * Real.pi) + Real.pi by ring,
        Real.sin_add_pi, abs_neg, ih]

private lemma abs_sin_ge_two_div_pi_mul_dist (n : ℕ) :
    (2 / Real.pi) * |(n : ℝ) - (round ((n : ℝ) / Real.pi) : ℝ) * Real.pi| ≤
      |Real.sin (n : ℝ)| := by
  let k : ℤ := round ((n : ℝ) / Real.pi)
  let u : ℝ := (n : ℝ) - (k : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu_le : |u| ≤ Real.pi / 2 := by
    have h1 : |(n : ℝ) / Real.pi - (k : ℝ)| ≤ 1 / 2 := abs_sub_round ((n : ℝ) / Real.pi)
    have h2 : |u| = |(n : ℝ) / Real.pi - (k : ℝ)| * Real.pi := by
      have : u = ((n : ℝ) / Real.pi - (k : ℝ)) * Real.pi := by
        dsimp only [u]; field_simp [hpi.ne']
      rw [this, abs_mul, abs_of_pos hpi]
    rw [h2]; nlinarith
  have hsin_eq : |Real.sin (n : ℝ)| = Real.sin |u| := by
    rw [← abs_sin_sub_int_mul_pi (n : ℝ) k]
    change |Real.sin u| = Real.sin |u|
    have hnn : 0 ≤ Real.sin |u| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg u) (by linarith)
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]; exact abs_of_nonneg (by rwa [abs_of_nonneg hu] at hnn)
    · rw [abs_of_nonpos hu, Real.sin_neg]
      rw [abs_of_nonpos hu, Real.sin_neg] at hnn
      exact abs_of_nonpos (by linarith)
  rw [hsin_eq]
  exact Real.mul_le_sin (abs_nonneg u) hu_le

private lemma round_abs_le (x : ℝ) (m : ℤ) :
    |x - (round x : ℝ)| ≤ |x - (m : ℝ)| := by
  by_contra h
  push Not at h
  have h1 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have h2 : |x - (m : ℝ)| < 1 / 2 := lt_of_lt_of_le h h1
  have hdiff : |(round x : ℝ) - (m : ℝ)| < 1 := by
    calc |(round x : ℝ) - (m : ℝ)|
        = |(x - (m : ℝ)) - (x - (round x : ℝ))| := by ring_nf
      _ ≤ |x - (m : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  have hdiffZ : |round x - m| < 1 := by
    have : ((|round x - m| : ℤ) : ℝ) < (1 : ℝ) := by
      rw [Int.cast_abs]; push_cast; exact hdiff
    exact_mod_cast this
  have hrm : round x = m := by have := abs_lt.mp hdiffZ; omega
  rw [hrm] at h
  exact lt_irrefl _ h

private lemma uniform_pi_bound_of_pi_exp
    (hpi : ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-(5 / 4 : ℝ)) ≤ |(q : ℝ) * Real.pi - (p : ℝ)| := by
  obtain ⟨Q, hQ2, hQ⟩ := hpi (9 / 4 : ℝ) (by norm_num)
  let I := Finset.Ico 1 Q
  have hIne : I.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let g : ℕ → ℝ := fun q => |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| * (q : ℝ) ^ (5 / 4 : ℝ)
  obtain ⟨q0, hq0_mem, hq0_min⟩ := Finset.exists_min_image I g hIne
  have hg_pos : 0 < g q0 := by
    have hq0_pos : 1 ≤ q0 := (Finset.mem_Ico.mp hq0_mem).1
    have hq0R : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast (show 0 < q0 by omega)
    refine mul_pos (abs_pos.mpr fun heq => ?_) (Real.rpow_pos_of_pos hq0R _)
    refine irrational_pi ⟨(round ((q0 : ℝ) * Real.pi) : ℚ) / (q0 : ℚ), ?_⟩
    push_cast; field_simp [hq0R.ne']; linarith
  refine ⟨min 1 (g q0), lt_min one_pos hg_pos, min_le_left _ _, fun p q hq1 => ?_⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  by_cases hqQ : Q ≤ q
  · have h1 := hQ p q hqQ
    have h2 : |(q : ℝ) * Real.pi - (p : ℝ)| = (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)| := by
      have : (q : ℝ) * Real.pi - (p : ℝ) = (q : ℝ) * (Real.pi - (p : ℝ) / (q : ℝ)) := by
        field_simp [hqR.ne']
      rw [this, abs_mul, abs_of_pos hqR]
    rw [h2]
    have hpow : (q : ℝ) * (q : ℝ) ^ (-(9 / 4 : ℝ)) = (q : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_one_add' hqR.le (by norm_num : (1 : ℝ) + -(9 / 4 : ℝ) ≠ 0)]
      norm_num
    calc min 1 (g q0) * (q : ℝ) ^ (-(5 / 4 : ℝ))
        ≤ 1 * (q : ℝ) ^ (-(5 / 4 : ℝ)) := by gcongr; exact min_le_left _ _
      _ = (q : ℝ) * (q : ℝ) ^ (-(9 / 4 : ℝ)) := by rw [one_mul, hpow]
      _ ≤ (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)| := by gcongr
  · have hq_mem : q ∈ I := Finset.mem_Ico.mpr ⟨hq1, by omega⟩
    have hC_le : min 1 (g q0) ≤ g q := (min_le_right _ _).trans (hq0_min q hq_mem)
    have hmul : g q * (q : ℝ) ^ (-(5 / 4 : ℝ)) = |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| := by
      dsimp only [g]
      rw [mul_assoc, ← Real.rpow_add hqR, add_neg_cancel, Real.rpow_zero, mul_one]
    calc min 1 (g q0) * (q : ℝ) ^ (-(5 / 4 : ℝ))
        ≤ g q * (q : ℝ) ^ (-(5 / 4 : ℝ)) := by gcongr
      _ = |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| := hmul
      _ ≤ |(q : ℝ) * Real.pi - (p : ℝ)| := round_abs_le ((q : ℝ) * Real.pi) p

private lemma card_spaced_Ico_le {N : ℕ} {S : Finset ℕ} {L : ℝ} (hL : 0 < L)
    (hS : S ⊆ Finset.Ico N (2 * N))
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → L ≤ (y : ℝ) - (x : ℝ)) :
    (S.card : ℝ) ≤ 1 + (N : ℝ) / L := by
  by_cases hcard : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have h2 : 0 ≤ (N : ℝ) / L := div_nonneg (Nat.cast_nonneg N) hL.le
    linarith
  · push Not at hcard
    let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin S.card, e i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
    have hstep : ∀ k : ℕ, (hk : k < S.card) →
        (e ⟨0, by omega⟩ : ℝ) + (k : ℝ) * L ≤ (e ⟨k, hk⟩ : ℝ) := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by show k < k + 1; omega)
        have hg := hgap _ (he_mem ⟨k, by omega⟩) _ (he_mem ⟨k + 1, hk⟩) hlt
        push_cast
        linarith
    have hlast := hstep (S.card - 1) (by omega)
    have h0_mem := Finset.mem_Ico.mp (hS (he_mem ⟨0, by omega⟩))
    have hl_mem := Finset.mem_Ico.mp (hS (he_mem ⟨S.card - 1, by omega⟩))
    have h0R : (N : ℝ) ≤ (e ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h0_mem.1
    have hlR : (e ⟨S.card - 1, by omega⟩ : ℝ) ≤ (2 * N : ℝ) := by
      exact_mod_cast hl_mem.2.le
    have hprod : ((S.card - 1 : ℕ) : ℝ) * L ≤ (N : ℝ) := by linarith
    have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hsub] at hprod
    have hdiv : (S.card : ℝ) - 1 ≤ (N : ℝ) / L := (le_div_iff₀ hL).mpr hprod
    linarith

private lemma geom_sum_le_of_gt_one {r : ℝ} (hr : 1 < r) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), r ^ m ≤ (r / (r - 1)) * r ^ M := by
  have hr1 : 0 < r - 1 := by linarith
  rw [geom_sum_eq hr.ne']
  rw [show (r ^ (M + 1) - 1) / (r - 1) ≤ (r / (r - 1)) * r ^ M ↔
      (r ^ (M + 1) - 1) / (r - 1) ≤ (r ^ (M + 1)) / (r - 1) by
    rw [pow_succ', div_mul_eq_mul_div]]
  exact div_le_div_of_nonneg_right (by linarith) hr1.le

private lemma flint_hills_summable_of_pi_exp
    (hpi : ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) :
    Summable (fun n : ℕ => 1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2)) := by
  obtain ⟨C, hC_pos, hC_le1, hC⟩ := uniform_pi_bound_of_pi_exp hpi
  let f : ℕ → ℝ := fun n => 1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n => by dsimp only [f]; positivity
  let k : ℕ → ℤ := fun n => round ((n : ℝ) / Real.pi)
  let d : ℕ → ℝ := fun n => |(n : ℝ) - (k n : ℝ) * Real.pi|
  have hd_lb : ∀ n : ℕ, 2 ≤ n → C * (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ d n := by
    intro n hn
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv_gt : (1 / 2 : ℝ) < (n : ℝ) / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    have hk_ge1 : (1 : ℤ) ≤ k n := by
      have h1 := abs_sub_round ((n : ℝ) / Real.pi)
      have h2 : (0 : ℝ) < (k n : ℝ) := by linarith [(abs_le.mp h1).2]
      have : (0 : ℤ) < k n := by exact_mod_cast h2
      omega
    have hk_le_n : k n ≤ (n : ℤ) := by
      have h1 := abs_sub_round ((n : ℝ) / Real.pi)
      have hdiv_lt : (n : ℝ) / Real.pi ≤ (n : ℝ) / 3 := by
        exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hpi3.le
      have h2 : (k n : ℝ) < (n : ℝ) + 1 := by linarith [(abs_le.mp h1).1]
      have : k n < (n : ℤ) + 1 := by exact_mod_cast h2
      omega
    let q : ℕ := (k n).toNat
    have hq_eq : (q : ℝ) = (k n : ℝ) := by
      have : (q : ℤ) = k n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hq1 : 1 ≤ q := by omega
    have hqn : q ≤ n := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hmono : (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (q : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hqR (by exact_mod_cast hqn) (by norm_num)
    have hstep := hC (n : ℤ) q hq1
    have hd_eq : |(q : ℝ) * Real.pi - ((n : ℤ) : ℝ)| = d n := by
      dsimp only [d]; rw [hq_eq, Int.cast_natCast, abs_sub_comm]
    rw [hd_eq] at hstep
    exact (mul_le_mul_of_nonneg_left hmono hC_pos.le).trans hstep
  have hspacing : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 →
      ∀ {n₁ n₂ : ℕ}, 1 ≤ n₁ → n₁ < n₂ → d n₁ < δ → d n₂ < δ →
        (C / (2 * δ)) ^ (4 / 5 : ℝ) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by
    intro δ hδ_pos hδ_le n₁ n₂ hn₁ hlt hd₁ hd₂
    let Δn : ℕ := n₂ - n₁
    let Δk : ℤ := k n₂ - k n₁
    have hΔn_pos : 1 ≤ Δn := by omega
    have hΔnR : (Δn : ℝ) = (n₂ : ℝ) - (n₁ : ℝ) := Nat.cast_sub hlt.le
    have hdiff : |(Δn : ℝ) - (Δk : ℝ) * Real.pi| < 2 * δ := by
      have heq : (Δn : ℝ) - (Δk : ℝ) * Real.pi =
          ((n₂ : ℝ) - (k n₂ : ℝ) * Real.pi) - ((n₁ : ℝ) - (k n₁ : ℝ) * Real.pi) := by
        rw [hΔnR]; dsimp only [Δk]; push_cast; ring
      rw [heq]
      calc |((n₂ : ℝ) - (k n₂ : ℝ) * Real.pi) - ((n₁ : ℝ) - (k n₁ : ℝ) * Real.pi)|
          ≤ d n₂ + d n₁ := abs_sub _ _
        _ < δ + δ := add_lt_add hd₂ hd₁
        _ = 2 * δ := by ring
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hΔnR_ge1 : (1 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast hΔn_pos
    have hΔk_pos : (1 : ℤ) ≤ Δk := by
      have h1 : (1 / 2 : ℝ) < (Δk : ℝ) * Real.pi := by linarith [(abs_lt.mp hdiff).2]
      have h2 : (0 : ℝ) < (Δk : ℝ) := by nlinarith [Real.pi_pos]
      have : (0 : ℤ) < Δk := by exact_mod_cast h2
      omega
    have hΔk_le : Δk ≤ (Δn : ℤ) := by
      have h1 : (Δk : ℝ) * Real.pi < (Δn : ℝ) + 1 / 2 := by linarith [(abs_lt.mp hdiff).1]
      have h2 : (Δk : ℝ) < (Δn : ℝ) + 1 := by nlinarith [Real.pi_pos]
      have : Δk < (Δn : ℤ) + 1 := by exact_mod_cast h2
      omega
    let q : ℕ := Δk.toNat
    have hq_eq : (q : ℝ) = (Δk : ℝ) := by
      have : (q : ℤ) = Δk := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hq1 : 1 ≤ q := by omega
    have hq_le : q ≤ Δn := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hΔnR_pos : (0 : ℝ) < (Δn : ℝ) := by linarith
    have hlb : C * (Δn : ℝ) ^ (-(5 / 4 : ℝ)) < 2 * δ := by
      have hmono : (Δn : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (q : ℝ) ^ (-(5 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hqR (by exact_mod_cast hq_le) (by norm_num)
      have hstep := hC (Δn : ℤ) q hq1
      have hd_eq : |(q : ℝ) * Real.pi - ((Δn : ℤ) : ℝ)| = |(Δn : ℝ) - (Δk : ℝ) * Real.pi| := by
        rw [hq_eq, Int.cast_natCast, abs_sub_comm]
      rw [hd_eq] at hstep
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hmono hC_pos.le).trans hstep) hdiff
    have hpow : C / (2 * δ) ≤ (Δn : ℝ) ^ (5 / 4 : ℝ) := by
      have h1 : C ≤ (2 * δ) * (Δn : ℝ) ^ (5 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hlb.le (Real.rpow_pos_of_pos hΔnR_pos (5 / 4 : ℝ)).le
        rw [mul_assoc, ← Real.rpow_add hΔnR_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
        exact hmul
      exact (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * δ)).mpr h1
    have hres := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ C / (2 * δ)) hpow (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [← Real.rpow_mul hΔnR_pos.le] at hres
    norm_num at hres
    rwa [← hΔnR]
  -- Dyadic block bound: for j ≥ 1, ∑_{n ∈ [2^j, 2^(j+1))} f n ≤ K_blk * (2^(-1/2))^j
  let K1 : ℝ := 4 * Real.pi ^ 2
  let K2 : ℝ := (4 / 3 : ℝ) * Real.pi ^ 2 * (2 : ℝ) ^ (5 / 2 : ℝ) / C ^ 2
  let r2 : ℝ := (2 : ℝ) ^ (6 / 5 : ℝ)
  have hr2_gt1 : 1 < r2 := Real.one_lt_rpow (by norm_num) (by norm_num)
  let K3 : ℝ := (r2 / (r2 - 1)) * Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) / C ^ (6 / 5 : ℝ))
  let K_blk : ℝ := K1 + K2 + K3
  have hblock : ∀ j : ℕ, 1 ≤ j →
      ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), f n ≤ K_blk * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
    intro j hj
    let N : ℕ := 2 ^ j
    have hN2 : 2 ≤ N := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNR_eq : (N : ℝ) = (2 : ℝ) ^ j := by simp [N]
    have hN_half : (N : ℝ) ^ (-(1 / 2 : ℝ)) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
      rw [hNR_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
    let B := Finset.Ico N (2 * N)
    let S_far := B.filter (fun n => (1 / 4 : ℝ) ≤ d n)
    let S_near := B.filter (fun n => d n < 1 / 4)
    have hsplit : ∑ n ∈ B, f n = ∑ n ∈ S_far, f n + ∑ n ∈ S_near, f n := by
      have hdisj : Disjoint S_far S_near := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by linarith)
      have hunion : S_far ∪ S_near = B := by
        ext n; simp only [S_far, S_near, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hd : (1 / 4 : ℝ) ≤ d n
          · exact Or.inl ⟨h, hd⟩
          · exact Or.inr ⟨h, lt_of_not_ge hd⟩
      rw [← hunion, Finset.sum_union hdisj]
    have hfar_le : ∑ n ∈ S_far, f n ≤ K1 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hterm : ∀ n ∈ S_far, f n ≤ 4 * Real.pi ^ 2 / (N : ℝ) ^ 3 := by
        intro n hn
        have hnB := (Finset.mem_filter.mp hn).1
        have hdn := (Finset.mem_filter.mp hn).2
        have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hnB).1
        have hsin : 1 / (2 * Real.pi) ≤ |Real.sin (n : ℝ)| := by
          have h1 := abs_sin_ge_two_div_pi_mul_dist n
          have h2 : (2 / Real.pi) * (1 / 4 : ℝ) ≤ (2 / Real.pi) * d n :=
            mul_le_mul_of_nonneg_left hdn (by positivity)
          have h3 : (2 / Real.pi) * (1 / 4 : ℝ) = 1 / (2 * Real.pi) := by ring
          linarith
        have hsin2 : 1 / (4 * Real.pi ^ 2) ≤ (Real.sin (n : ℝ)) ^ 2 := by
          have hsq : (1 / (2 * Real.pi)) ^ 2 ≤ |Real.sin (n : ℝ)| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsin 2
          rw [sq_abs] at hsq
          calc 1 / (4 * Real.pi ^ 2) = (1 / (2 * Real.pi)) ^ 2 := by ring
            _ ≤ (Real.sin (n : ℝ)) ^ 2 := hsq
        have hden : (N : ℝ) ^ 3 * (1 / (4 * Real.pi ^ 2)) ≤ (n : ℝ) ^ 3 * (Real.sin (n : ℝ)) ^ 2 := by
          gcongr
        dsimp only [f]
        calc 1 / ((n : ℝ) ^ 3 * (Real.sin (n : ℝ)) ^ 2)
            ≤ 1 / ((N : ℝ) ^ 3 * (1 / (4 * Real.pi ^ 2))) :=
              one_div_le_one_div_of_le (by positivity) hden
          _ = 4 * Real.pi ^ 2 / (N : ℝ) ^ 3 := by field_simp [Real.pi_pos.ne', hNR_pos.ne']
      have hcard : (S_far.card : ℝ) ≤ (N : ℝ) := by
        have h1 : S_far.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : B.card = N := by simp [B]; omega
        exact_mod_cast (h1.trans_eq h2)
      calc ∑ n ∈ S_far, f n
          ≤ ∑ _n ∈ S_far, (4 * Real.pi ^ 2 / (N : ℝ) ^ 3) := Finset.sum_le_sum hterm
        _ = (S_far.card : ℝ) * (4 * Real.pi ^ 2 / (N : ℝ) ^ 3) := by simp
        _ ≤ (N : ℝ) * (4 * Real.pi ^ 2 / (N : ℝ) ^ 3) := by gcongr
        _ = K1 * (N : ℝ) ^ (-2 : ℝ) := by
          dsimp only [K1]
          rw [Real.rpow_neg hNR_pos.le, Real.rpow_two]; field_simp [hNR_pos.ne']
        _ ≤ K1 * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
            (by positivity)
    -- Bound S_near by dyadic shells in d(n): (1/2)^(m+1) ≤ d n < (1/2)^m for 2 ≤ m ≤ m0
    have hnear_le : ∑ n ∈ S_near, f n ≤ (K2 + K3) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      let thr : ℝ := C * (2 * (N : ℝ)) ^ (-(5 / 4 : ℝ))
      have hthr_pos : 0 < thr := by positivity
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hthr_pos (by norm_num : (1 / 2 : ℝ) < 1)
      let mSet := (Finset.range (M + 1)).filter (fun m => 2 ≤ m ∧ thr ≤ (1 / 2 : ℝ) ^ m)
      by_cases hmEmpty : mSet = ∅
      · have hSnEmpty : S_near = ∅ := by
          ext n; simp only [Finset.notMem_empty, iff_false]
          intro hn
          have hnB := (Finset.mem_filter.mp hn).1
          have hdn_lt := (Finset.mem_filter.mp hn).2
          have hn_ge2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hnB).1; omega
          have hn_lt : (n : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast (Finset.mem_Ico.mp hnB).2.le
          have hdn_ge : thr ≤ d n := by
            have h1 := hd_lb n hn_ge2
            have h2 : (2 * (N : ℝ)) ^ (-(5 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < n by omega)) hn_lt (by norm_num)
            exact (mul_le_mul_of_nonneg_left h2 hC_pos.le).trans h1
          have h2_in : 2 ∈ mSet := by
            simp only [mSet, Finset.mem_filter, Finset.mem_range]
            refine ⟨?_, le_rfl, ?_⟩
            · by_contra hle; push Not at hle
              have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ M :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
            · norm_num at hdn_lt ⊢; linarith
          rw [hmEmpty] at h2_in; exact Finset.notMem_empty 2 h2_in
        rw [hSnEmpty, Finset.sum_empty]
        positivity
      · have hmNe : mSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hmEmpty
        let m0 : ℕ := mSet.max' hmNe
        have hm0_mem : m0 ∈ mSet := Finset.max'_mem mSet hmNe
        have hm0_thr : thr ≤ (1 / 2 : ℝ) ^ m0 := (Finset.mem_filter.mp hm0_mem).2.2
        have h2m0_le : (2 : ℝ) ^ m0 ≤ (2 * (N : ℝ)) ^ (5 / 4 : ℝ) / C := by
          have h1 : C * (2 : ℝ) ^ m0 ≤ (2 * (N : ℝ)) ^ (5 / 4 : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right hm0_thr (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (5 / 4 : ℝ) * (2 : ℝ) ^ m0)
            have hlhs : thr * ((2 * (N : ℝ)) ^ (5 / 4 : ℝ) * (2 : ℝ) ^ m0) = C * (2 : ℝ) ^ m0 := by
              dsimp only [thr]
              rw [mul_assoc, ← mul_assoc ((2 * (N : ℝ)) ^ (-(5 / 4 : ℝ))),
                  ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]
            have hrhs : (1 / 2 : ℝ) ^ m0 * ((2 * (N : ℝ)) ^ (5 / 4 : ℝ) * (2 : ℝ) ^ m0) = (2 * (N : ℝ)) ^ (5 / 4 : ℝ) := by
              rw [mul_left_comm, ← mul_pow]; norm_num
            linarith
          exact (le_div_iff₀ hC_pos).mpr (by linarith)
        -- Every n ∈ S_near belongs to shell m for some m ∈ mSet
        let shell : ℕ → Finset ℕ := fun m =>
          B.filter (fun n => (1 / 2 : ℝ) ^ (m + 1) ≤ d n ∧ d n < (1 / 2 : ℝ) ^ m)
        have hcover : S_near ⊆ mSet.biUnion shell := by
          intro n hn
          have hnB := (Finset.mem_filter.mp hn).1
          have hdn_lt := (Finset.mem_filter.mp hn).2
          have hn_ge2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hnB).1; omega
          have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hnB).2.le
          have hdn_ge : thr ≤ d n := by
            have h1 := hd_lb n hn_ge2
            have h2 : (2 * (N : ℝ)) ^ (-(5 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < n by omega)) hn_le (by norm_num)
            exact (mul_le_mul_of_nonneg_left h2 hC_pos.le).trans h1
          let J := (Finset.range (M + 1)).filter (fun m => d n < (1 / 2 : ℝ) ^ m)
          have h2_in_J : 2 ∈ J := by
            simp only [J, Finset.mem_filter, Finset.mem_range]
            refine ⟨?_, by norm_num; exact hdn_lt⟩
            by_contra hle; push Not at hle
            have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ M :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
          let m := J.max' ⟨2, h2_in_J⟩
          have hm_in_J : m ∈ J := Finset.max'_mem J ⟨2, h2_in_J⟩
          have hm_ge2 : 2 ≤ m := Finset.le_max' J 2 h2_in_J
          have hm_ltM : m < M := by
            have hm_leM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_in_J).1)
            by_contra hge; have hm_eq : m = M := by omega
            have hlt_dn := (Finset.mem_filter.mp hm_in_J).2
            rw [hm_eq] at hlt_dn; linarith
          have hm1_ge : (1 / 2 : ℝ) ^ (m + 1) ≤ d n := by
            by_contra hlt_m1; push Not at hlt_m1
            have hm1_in_J : m + 1 ∈ J :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt_m1⟩
            have := Finset.le_max' J (m + 1) hm1_in_J
            omega
          have hm_in_mSet : m ∈ mSet := by
            simp only [mSet, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hm_ge2, hdn_ge.trans (Finset.mem_filter.mp hm_in_J).2.le⟩
          exact Finset.mem_biUnion.mpr ⟨m, hm_in_mSet,
            Finset.mem_filter.mpr ⟨hnB, hm1_ge, (Finset.mem_filter.mp hm_in_J).2⟩⟩
        have hshell_disj : Set.PairwiseDisjoint (mSet : Set ℕ) shell := by
          intro m₁ _ m₂ _ hne
          refine Finset.disjoint_left.mpr (fun n hn₁ hn₂ => ?_)
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hpow : (1 / 2 : ℝ) ^ m₂ ≤ (1 / 2 : ℝ) ^ (m₁ + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith [h1.1, h2.2]
          · have hpow : (1 / 2 : ℝ) ^ m₁ ≤ (1 / 2 : ℝ) ^ (m₂ + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith [h2.1, h1.2]
        have hsum_le1 : ∑ n ∈ S_near, f n ≤ ∑ m ∈ mSet, ∑ n ∈ shell m, f n := by
          rw [← Finset.sum_biUnion hshell_disj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => hf_nn _)
        have hshell_le : ∀ m ∈ mSet,
            ∑ n ∈ shell m, f n ≤
              (Real.pi ^ 2 / (N : ℝ) ^ 3) * (4 : ℝ) ^ m +
              (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) * r2 ^ m := by
          intro m hm
          have hm_ge2 : 2 ≤ m := (Finset.mem_filter.mp hm).2.1
          have hδ_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
          have hδ_le : (1 / 2 : ℝ) ^ m ≤ 1 / 4 := by
            calc (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 2 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge2
              _ = 1 / 4 := by norm_num
          have hterm : ∀ n ∈ shell m, f n ≤ Real.pi ^ 2 * (4 : ℝ) ^ m / (N : ℝ) ^ 3 := by
            intro n hn
            have hnB := (Finset.mem_filter.mp hn).1
            have hdn_ge := (Finset.mem_filter.mp hn).2.1
            have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hnB).1
            have hsin : (2 / Real.pi) * (1 / 2 : ℝ) ^ (m + 1) ≤ |Real.sin (n : ℝ)| :=
              (mul_le_mul_of_nonneg_left hdn_ge (by positivity)).trans (abs_sin_ge_two_div_pi_mul_dist n)
            have hsin2 : (1 / (Real.pi ^ 2 * (4 : ℝ) ^ m)) ≤ (Real.sin (n : ℝ)) ^ 2 := by
              have hsq : ((2 / Real.pi) * (1 / 2 : ℝ) ^ (m + 1)) ^ 2 ≤ |Real.sin (n : ℝ)| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hsin 2
              rw [sq_abs] at hsq
              have hsimp : ((2 / Real.pi) * (1 / 2 : ℝ) ^ (m + 1)) ^ 2 = 1 / (Real.pi ^ 2 * (4 : ℝ) ^ m) := by
                have h4 : ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 = 1 / (4 * (4 : ℝ) ^ m) := by
                  rw [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring, pow_add, pow_mul]
                  have hhalf : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
                  rw [hhalf, one_div_pow]; ring
                rw [mul_pow, h4]; field_simp [Real.pi_pos.ne']; ring
              linarith
            have hden : (N : ℝ) ^ 3 * (1 / (Real.pi ^ 2 * (4 : ℝ) ^ m)) ≤ (n : ℝ) ^ 3 * (Real.sin (n : ℝ)) ^ 2 := by
              gcongr
            dsimp only [f]
            calc 1 / ((n : ℝ) ^ 3 * (Real.sin (n : ℝ)) ^ 2)
                ≤ 1 / ((N : ℝ) ^ 3 * (1 / (Real.pi ^ 2 * (4 : ℝ) ^ m))) :=
                  one_div_le_one_div_of_le (by positivity) hden
              _ = Real.pi ^ 2 * (4 : ℝ) ^ m / (N : ℝ) ^ 3 := by
                  field_simp [Real.pi_pos.ne', hNR_pos.ne']
          let L : ℝ := (C / (2 * (1 / 2 : ℝ) ^ m)) ^ (4 / 5 : ℝ)
          have hL_pos : 0 < L := by positivity
          have hcard : ((shell m).card : ℝ) ≤ 1 + (N : ℝ) / L := by
            refine card_spaced_Ico_le hL_pos (Finset.filter_subset _ _) (fun x hx y hy hxy => ?_)
            have hx1 : 1 ≤ x := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1; omega
            exact hspacing hδ_pos hδ_le hx1 hxy (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2
          have hL_inv : 1 / L = (2 / C) ^ (4 / 5 : ℝ) * ((2 : ℝ) ^ (-(4 / 5 : ℝ))) ^ m := by
            dsimp only [L]
            rw [one_div, ← Real.rpow_neg (by positivity),
                show C / (2 * (1 / 2 : ℝ) ^ m) = (C / 2) * (2 : ℝ) ^ m by
                  rw [one_div, inv_pow]; field_simp,
                Real.mul_rpow (by positivity) (by positivity),
                Real.rpow_neg (by positivity), ← one_div,
                show (1 : ℝ) / (C / 2) ^ (4 / 5 : ℝ) = (2 / C) ^ (4 / 5 : ℝ) by
                  rw [Real.div_rpow hC_pos.le (by norm_num), Real.div_rpow (by norm_num) hC_pos.le]
                  field_simp,
                ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
                mul_comm (m : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          have h4_mul : (4 : ℝ) ^ m * ((2 : ℝ) ^ (-(4 / 5 : ℝ))) ^ m = r2 ^ m := by
            rw [← mul_pow]
            congr 1
            dsimp only [r2]
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
            norm_num
          calc ∑ n ∈ shell m, f n
              ≤ ∑ _n ∈ shell m, (Real.pi ^ 2 * (4 : ℝ) ^ m / (N : ℝ) ^ 3) := Finset.sum_le_sum hterm
            _ = ((shell m).card : ℝ) * (Real.pi ^ 2 * (4 : ℝ) ^ m / (N : ℝ) ^ 3) := by simp
            _ ≤ (1 + (N : ℝ) / L) * (Real.pi ^ 2 * (4 : ℝ) ^ m / (N : ℝ) ^ 3) := by gcongr
            _ = (Real.pi ^ 2 / (N : ℝ) ^ 3) * (4 : ℝ) ^ m +
                (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) * r2 ^ m := by
              rw [show (N : ℝ) / L = (N : ℝ) * (1 / L) by ring, hL_inv]
              have hNne : (N : ℝ) ≠ 0 := hNR_pos.ne'
              calc (1 + (N : ℝ) * ((2 / C) ^ (4 / 5 : ℝ) * ((2 : ℝ) ^ (-(4 / 5 : ℝ))) ^ m)) *
                    (Real.pi ^ 2 * (4 : ℝ) ^ m / (N : ℝ) ^ 3)
                  = (Real.pi ^ 2 / (N : ℝ) ^ 3) * (4 : ℝ) ^ m +
                    (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) *
                      ((4 : ℝ) ^ m * ((2 : ℝ) ^ (-(4 / 5 : ℝ))) ^ m) := by
                    field_simp [hNne]
                _ = _ := by rw [h4_mul]
        have hmSet_sub : mSet ⊆ Finset.range (m0 + 1) := fun m hm =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' mSet m hm))
        have hsum_le2 : ∑ m ∈ mSet, ∑ n ∈ shell m, f n ≤
            (Real.pi ^ 2 / (N : ℝ) ^ 3) * ∑ m ∈ Finset.range (m0 + 1), (4 : ℝ) ^ m +
            (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) * ∑ m ∈ Finset.range (m0 + 1), r2 ^ m := by
          calc ∑ m ∈ mSet, ∑ n ∈ shell m, f n
              ≤ ∑ m ∈ mSet, ((Real.pi ^ 2 / (N : ℝ) ^ 3) * (4 : ℝ) ^ m +
                  (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) * r2 ^ m) :=
                Finset.sum_le_sum hshell_le
            _ ≤ ∑ m ∈ Finset.range (m0 + 1), ((Real.pi ^ 2 / (N : ℝ) ^ 3) * (4 : ℝ) ^ m +
                  (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) * r2 ^ m) :=
                Finset.sum_le_sum_of_subset_of_nonneg hmSet_sub (fun _ _ _ => by positivity)
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h4m0 : (4 : ℝ) ^ m0 ≤ (2 : ℝ) ^ (5 / 2 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) / C ^ 2 := by
          have h1 : (4 : ℝ) ^ m0 = ((2 : ℝ) ^ m0) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h1]
          calc ((2 : ℝ) ^ m0) ^ 2
              ≤ ((2 * (N : ℝ)) ^ (5 / 4 : ℝ) / C) ^ 2 := by gcongr
            _ = ((2 * (N : ℝ)) ^ (5 / 4 : ℝ)) ^ 2 / C ^ 2 := div_pow _ _ _
            _ = (2 * (N : ℝ)) ^ (5 / 2 : ℝ) / C ^ 2 := by
                rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (5 / 4 : ℝ)) 2,
                    ← Real.rpow_mul (by positivity)]; norm_num
            _ = (2 : ℝ) ^ (5 / 2 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) / C ^ 2 := by
                rw [Real.mul_rpow (by norm_num) hNR_pos.le]
        have hr2m0 : r2 ^ m0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) / C ^ (6 / 5 : ℝ) := by
          have h1 : r2 ^ m0 = ((2 : ℝ) ^ m0) ^ (6 / 5 : ℝ) := by
            dsimp only [r2]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (6 / 5 : ℝ)) m0, ← Real.rpow_mul (by norm_num),
                mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [h1]
          calc ((2 : ℝ) ^ m0) ^ (6 / 5 : ℝ)
              ≤ ((2 * (N : ℝ)) ^ (5 / 4 : ℝ) / C) ^ (6 / 5 : ℝ) :=
                Real.rpow_le_rpow (by positivity) h2m0_le (by norm_num)
            _ = ((2 * (N : ℝ)) ^ (5 / 4 : ℝ)) ^ (6 / 5 : ℝ) / C ^ (6 / 5 : ℝ) :=
                Real.div_rpow (by positivity) hC_pos.le _
            _ = (2 * (N : ℝ)) ^ (3 / 2 : ℝ) / C ^ (6 / 5 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
            _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) / C ^ (6 / 5 : ℝ) := by
                rw [Real.mul_rpow (by norm_num) hNR_pos.le]
        have hpart1 : (Real.pi ^ 2 / (N : ℝ) ^ 3) * ∑ m ∈ Finset.range (m0 + 1), (4 : ℝ) ^ m ≤
            K2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hgs := geom_sum_le_of_gt_one (by norm_num : (1 : ℝ) < 4) m0
          have hgs' : ∑ m ∈ Finset.range (m0 + 1), (4 : ℝ) ^ m ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ m0 := by
            simpa [show (4 : ℝ) / (4 - 1) = 4 / 3 by norm_num] using hgs
          have hpowN : (N : ℝ) ^ (5 / 2 : ℝ) / (N : ℝ) ^ 3 = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_sub hNR_pos]; norm_num
          calc (Real.pi ^ 2 / (N : ℝ) ^ 3) * ∑ m ∈ Finset.range (m0 + 1), (4 : ℝ) ^ m
              ≤ (Real.pi ^ 2 / (N : ℝ) ^ 3) * ((4 / 3 : ℝ) * ((2 : ℝ) ^ (5 / 2 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) / C ^ 2)) := by
                gcongr; exact hgs'.trans (mul_le_mul_of_nonneg_left h4m0 (by norm_num))
            _ = K2 * ((N : ℝ) ^ (5 / 2 : ℝ) / (N : ℝ) ^ 3) := by dsimp only [K2]; ring
            _ = K2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hpowN]
        have hpart2 : (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) * ∑ m ∈ Finset.range (m0 + 1), r2 ^ m ≤
            K3 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hgs := geom_sum_le_of_gt_one hr2_gt1 m0
          have hpowN : (N : ℝ) ^ (3 / 2 : ℝ) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hNR_pos]; norm_num
          calc (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) * ∑ m ∈ Finset.range (m0 + 1), r2 ^ m
              ≤ (Real.pi ^ 2 * (2 / C) ^ (4 / 5 : ℝ) / (N : ℝ) ^ 2) *
                  ((r2 / (r2 - 1)) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) / C ^ (6 / 5 : ℝ))) := by
                have hr2_sub : 0 < r2 - 1 := by linarith
                have hr2_div_nn : 0 ≤ r2 / (r2 - 1) := div_nonneg (by positivity) hr2_sub.le
                exact mul_le_mul_of_nonneg_left
                  (hgs.trans (mul_le_mul_of_nonneg_left hr2m0 hr2_div_nn)) (by positivity)
            _ = K3 * ((N : ℝ) ^ (3 / 2 : ℝ) / (N : ℝ) ^ 2) := by dsimp only [K3]; ring
            _ = K3 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hpowN]
        linarith [hsum_le1, hsum_le2, hpart1, hpart2]
    rw [hsplit, ← hN_half]
    dsimp only [K_blk]
    linarith [hfar_le, hnear_le]
  -- Conclude Summable f via uniform bound on partial sums
  let qg : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hqg_nn : 0 ≤ qg := by positivity
  have hqg_lt1 : qg < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgeom : Summable (fun j : ℕ => K_blk * qg ^ j) :=
    (summable_geometric_of_lt_one hqg_nn hqg_lt1).mul_left K_blk
  refine summable_of_sum_range_le hf_nn (c := f 0 + f 1 + ∑' j : ℕ, K_blk * qg ^ j) (fun M => ?_)
  have hsub : Finset.range M ⊆ Finset.range (2 ^ (M + 1)) :=
    Finset.range_mono (by
      have h1 : M < 2 ^ M := Nat.lt_two_pow_self
      have h2 : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  have hle1 : ∑ n ∈ Finset.range M, f n ≤ ∑ n ∈ Finset.range (2 ^ (M + 1)), f n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)
  have hdyad : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.range (2 ^ K), f n =
        f 0 + f 1 + ∑ j ∈ Finset.Ico 1 K, ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), f n := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      by_cases hK0 : K = 0
      · subst hK0; simp [Finset.sum_range_succ]
      · have hK1 : 1 ≤ K := by omega
        have hpart : ∑ n ∈ Finset.range (2 ^ (K + 1)), f n =
            ∑ n ∈ Finset.range (2 ^ K), f n + ∑ n ∈ Finset.Ico (2 ^ K) (2 * 2 ^ K), f n := by
          rw [show 2 ^ (K + 1) = 2 * 2 ^ K by ring, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
          exact (Finset.sum_Ico_consecutive f (Nat.zero_le (2 ^ K)) (by omega : 2 ^ K ≤ 2 * 2 ^ K)).symm
        rw [hpart, ih hK1, add_assoc]
        congr 1
        rw [Finset.sum_Ico_succ_top hK1]
  have hle2 := hdyad (M + 1) (by omega)
  have hle3 : ∑ j ∈ Finset.Ico 1 (M + 1), ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), f n ≤
      ∑ j ∈ Finset.range (M + 1), K_blk * qg ^ j := by
    calc ∑ j ∈ Finset.Ico 1 (M + 1), ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), f n
        ≤ ∑ j ∈ Finset.Ico 1 (M + 1), K_blk * qg ^ j :=
          Finset.sum_le_sum (fun j hj => hblock j (Finset.mem_Ico.mp hj).1)
      _ ≤ ∑ j ∈ Finset.range (M + 1), K_blk * qg ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun j _ _ => by
              have hKnn : 0 ≤ K_blk := by
                have hr2_sub : 0 < r2 - 1 := by linarith
                dsimp only [K_blk, K1, K2, K3]
                positivity
              exact mul_nonneg hKnn (pow_nonneg hqg_nn j))
  have hle4 : ∑ j ∈ Finset.range (M + 1), K_blk * qg ^ j ≤ ∑' j : ℕ, K_blk * qg ^ j :=
    hgeom.sum_le_tsum (Finset.range (M + 1)) (fun j _ => by
      have hKnn : 0 ≤ K_blk := by
        have hr2_sub : 0 < r2 - 1 := by linarith
        dsimp only [K_blk, K1, K2, K3]
        positivity
      exact mul_nonneg hKnn (pow_nonneg hqg_nn j))
  linarith [hle1, hle2, hle3, hle4]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_13356.main := by
  intro h1 h2
  exact flint_hills_summable_of_pi_exp (pi_exp (excl h1 h2))

end OMA.R_arxiv_2208_13356_R3
