import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The leading fringe transition as a bin series -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The bin window of a real point carries the bin weights, which sum to one. -/
private lemma binBump_window_sum_complex (u : ℝ) :
    ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
  have h := finsum_binBump_mul u (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  have hr : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) = 1 := by
    rw [← h]
    exact finsum_binBump_eq_one u
  exact_mod_cast hr

/-- A bin series with complex coefficients is the finite sum over the bin window. -/
private lemma finsum_binBump_mul_complex (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simpa only [Complex.real_smul] using h

/-- The parent label on the leading band is the central function: its first and fourth branches
both give the jet, and the absence hypothesis excludes the zero branch. -/
private lemma additiveRawFun_parent_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (t : TransitionRequest m) (hband : t.band = additiveOuterLeadNode hmodel G)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (x : ComplexSpace (n + k)) :
    additiveRawFun hmodel X G word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x =
      X.jet word (chartClock0Val G x) (chartClock1Val G x)
        (chartBoundedOrd G (complexOrdinaryPart x)) := by
  have hval : t.band.val = (additiveOuterLeadNode hmodel G).val := congrArg Fin.val hband
  unfold additiveRawFun
  by_cases h0 : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 = 0
  · rw [if_pos h0]
    rfl
  · have hlast : ¬ (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 = Fin.last m := by
      intro h
      have h2 : t.band.val = m := congrArg Fin.val h
      have h3 := t.band.isLt
      omega
    have hle : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤
        (additiveOuterLeadNode hmodel G).val := hval.le
    rw [if_neg h0, if_neg hpres, dif_neg hlast, if_pos hle]
    rfl

/-- The child of the leading band with a present prefix extension is past the leading node: it is
present, not terminal and off the central branch, so its raw function is the prefix value. -/
private lemma additiveRawFun_child_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (t : TransitionRequest m) (hband : t.band = additiveOuterLeadNode hmodel G)
    (c : ℝ) (hc : c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues) (x : ComplexSpace (n + k)) :
    additiveRawFun hmodel X G word t.sign (PacketLabel.child t.band t.prefixValues c) x =
      additivePrefixValue hmodel X G word t.sign (t.band.val + 1)
        (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x := by
  have hval : t.band.val = (additiveOuterLeadNode hmodel G).val := congrArg Fin.val hband
  have hlt : t.band.val + 1 < m := by
    have h1 := (lead_succ_le_outerBins hmodel G).1
    have h2 := flagFirstIndex_lt_of_pos_local (outerLead_coeff_pos_local hmodel G).1
    omega
  have hnot0 : ¬ ((PacketLabel.child t.band t.prefixValues c).1 = 0) := by
    intro h
    have h2 : t.band.val + 1 = 0 := congrArg Fin.val h
    omega
  have habs : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign (PacketLabel.child t.band t.prefixValues c) := by
    rintro ⟨j, h, hnot⟩
    have hj : j = t.band := Fin.ext (by
      have h' : j.val + 1 = t.band.val + 1 := h
      omega)
    subst hj
    apply hnot
    have e1 : (PacketLabel.child t.band t.prefixValues c).2 ⟨t.band.val, Nat.lt_succ_self _⟩ = c := by
      show (Fin.snoc (α := fun _ => ℝ) t.prefixValues c (Fin.last t.band.val) : ℝ) = c
      simp
    have e2 : (fun i : Fin t.band.val =>
        (PacketLabel.child t.band t.prefixValues c).2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          t.prefixValues := by
      funext i
      show (Fin.snoc (α := fun _ => ℝ) t.prefixValues c (Fin.castSucc i) : ℝ) = t.prefixValues i
      simp
    convert hc using 3
  have hlast : ¬ ((PacketLabel.child t.band t.prefixValues c).1 = Fin.last m) := by
    intro h
    have h2 : t.band.val + 1 = m := congrArg Fin.val h
    omega
  have hle : ¬ ((PacketLabel.child t.band t.prefixValues c).1.val ≤
      (additiveOuterLeadNode hmodel G).val) := by
    intro h
    have h2 : t.band.val + 1 ≤ (additiveOuterLeadNode hmodel G).val := h
    omega
  unfold additiveRawFun
  rw [if_neg hnot0, if_neg habs, dif_neg hlast, if_neg hle]
  rfl

/-- At the outer leading band, the transition function of a present parent with children `terms`
(all of them children of the tree) is the outer anchor bin series of the central function minus
the extracted exponentials times the outer bins of the children's prefix values.

Proof sketch: unfold `additiveTransitionFun`, `additiveRawFun` (`PrefixTransitionDefs.lean`).
Parent label `⟨t.band.castSucc, t.prefixValues⟩`: if its node is `0` the first branch, otherwise
`hpres` and `t.band.val ≤ i` (from `hband`) give the fourth branch; both are the central function.
Child `PacketLabel.child t.band t.prefixValues c = ⟨⟨t.band.val + 1, _⟩, Fin.snoc …⟩`
(`Blueprint/PacketCoefficients.lean:30`): node `≠ 0`; present since `c ∈ children`
(`labelAbsent_local`, `ChargeChart.lean:1166`: the last entry is `c`, its prefix is
`t.prefixValues`, `Fin.snoc_last`, `Fin.snoc_castSucc`); not terminal since
`t.band.val + 1 ≤ flagFirstIndex (F.coefficient i) < m` (`lead_succ_le_outerBins`, `OuterBins.lean`;
`flagFirstIndex_lt_of_pos_local`, `outerLead_coeff_pos_local`); after the lead; so its raw function
is `additivePrefixValue … (t.band.val + 1) _ (Fin.snoc t.prefixValues c)`, which is the bin series by
`additivePrefixValue_eq_outerBins` with `lead_succ_le_outerBins`. Then with `u := 16 (outerLeadLog x).re`,
rewrite each `∑ᶠ` as the finite sum over `Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2)` (`finsum_binBump_mul`,
`PrefixShifts.lean:223`, with `(r : ℂ) * z = r • z`), use `finsum_binBump_eq_one` for the central
term, and `Finset.mul_sum`, `Finset.sum_comm`, `Finset.sum_sub_distrib`.
Source: `06-additive.tex:1279–1312`; `07-regular.tex:433–509`. -/
theorem additiveTransitionFun_lead_bins (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (t : TransitionRequest m) (hband : t.band = additiveOuterLeadNode hmodel G)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (x : ComplexSpace (n + k)) :
    additiveTransitionFun hmodel X G word t terms x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        (X.jet word (chartClock0Val G x) (chartClock1Val G x)
            (chartBoundedOrd G (complexOrdinaryPart x)) -
          ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
            additiveOuterBinTerm hmodel X G word t.sign (t.band.val + 1)
              (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
              p x) := by
  have hval : t.band.val = (additiveOuterLeadNode hmodel G).val := congrArg Fin.val hband
  have hlead := lead_succ_le_outerBins hmodel G
  have hs : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    rw [hval]
    exact hlead.1
  have hpr : ∀ r0, G.clockExpression 0 = .primary r0 → t.band.val + 1 ≤
      min (primaryLead (G.primary r0)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0)))) := by
    intro r0 hc
    rw [hval]
    exact hlead.2 r0 hc
  have hchild : ∀ c ∈ terms, additiveRawFun hmodel X G word t.sign
      (PacketLabel.child t.band t.prefixValues c) x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        additiveOuterBinTerm hmodel X G word t.sign (t.band.val + 1)
          (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
          p x := by
    intro c hc
    rw [additiveRawFun_child_lead hmodel X G word t hband c (hterms c hc) x]
    exact additivePrefixValue_eq_outerBins hmodel X G word t.sign (t.band.val + 1)
      (Nat.succ_le_of_lt t.band.isLt) _ hs hpr x
  have hsum : ∑ c ∈ terms,
      Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
        additiveRawFun hmodel X G word t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
        ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
          additiveOuterBinTerm hmodel X G word t.sign (t.band.val + 1)
            (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
            p x :=
    Finset.sum_congr rfl (fun c hc => by rw [hchild c hc])
  have hmain : ∀ c ∈ terms,
      Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
        (∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
          additiveOuterBinTerm hmodel X G word t.sign (t.band.val + 1)
            (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
            p x) =
      ∑ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x).re⌋ - 1)
          (⌊16 * (outerLeadLog hmodel G x).re⌋ + 2),
        (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
          (Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
            additiveOuterBinTerm hmodel X G word t.sign (t.band.val + 1)
              (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
              p x) := by
    intro c _
    rw [finsum_binBump_mul_complex, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  unfold additiveTransitionFun
  rw [additiveRawFun_parent_lead hmodel X G word t hband hpres x, hsum,
    Finset.sum_congr rfl hmain, finsum_binBump_mul_complex]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, binBump_window_sum_complex, one_mul, Finset.sum_comm]

end Hilbert16.AdditiveA
