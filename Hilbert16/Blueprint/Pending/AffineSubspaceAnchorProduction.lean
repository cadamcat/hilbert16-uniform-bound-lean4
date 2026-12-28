import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceAvailability
import Hilbert16.Blueprint.FlagCalculus.AffineSourceBandEvaluation
import Hilbert16.Blueprint.FlagCalculus.AffineTargetClocks
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolationFamily
import Hilbert16.Blueprint.FlagCalculus.CompleteOrdinarySources
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.HigherInterpolationBounds
import Hilbert16.Blueprint.FlagCalculus.HigherInterpolationBoundsGoal
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.InterpolantRealBounds
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorFamilies
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorTests
import Hilbert16.Blueprint.FlagCalculus.OneScaleControlledTests
import Hilbert16.Blueprint.FlagCalculus.OneScaleGeometrySeeds
import Hilbert16.Blueprint.FlagCalculus.OneScaleSelectedStates
import Hilbert16.Blueprint.FlagCalculus.OneScaleSourceBounds
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.RealAnchorInterpolation
import Hilbert16.Blueprint.FlagCalculus.RealAnchorValues
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.Blueprint.Pending.DerivConstMulLe
import Hilbert16.Blueprint.Pending.InterpolantDerivBound
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationAnchor
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationJets
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.ImplicitRoots.InterpolationTerms
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.ImplicitRoots.StripTanh
import Hilbert16.InversePackets.ImplicitTrial.Pending.SelectedInterpolantComplexJets
import Hilbert16.PacketCalculus.EvaluationWindow
/-! # Anchor families inside ordinary subspaces for the affine source -/

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private theorem realJet_complex_const_mul (c : ℂ) (f : ℝ → ℂ) (a : ℕ) :
    realJet a (fun u => c * f u) = fun u => c * realJet a f u := by
  funext u
  have h : iteratedDeriv a (fun u => c * f u) u = c * iteratedDeriv a f u :=
    iteratedDeriv_const_mul_field (n := a) (x := u) (c := c) (f := f)
  change ((deriv)^[a]) (fun u => c * f u) u = c * ((deriv)^[a]) f u
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  exact h

private def scaleScalarOrdinaryTest {N : ℕ} (c : ℝ)
    (T : OrdinaryTest 1 (0 : Space 1) N) : OrdinaryTest 1 (0 : Space 1) N where
  domain := T.domain
  domain_open := T.domain_open
  value := fun z j => (c : ℂ) * T.value z j
  holomorphic := by
    intro z hz
    apply analyticAt_pi_iff.mpr
    intro j
    exact (analyticAt_const.mul ((analyticAt_pi_iff.mp (T.holomorphic z hz)) j))
  real_symmetric := by
    intro z hz hz'
    funext j
    have h := congrFun (T.real_symmetric z hz hz') j
    simpa [Complex.star_def, map_mul] using
      congrArg (fun w : ℂ => (c : ℂ) * w) h
  start := T.start
  halfWidth := T.halfWidth
  halfWidth_positive := T.halfWidth_positive
  forward_domain := T.forward_domain
  real_reference := fun u j => c * T.real_reference u j
  real_agreement := by
    intro u hu
    funext j
    simp [T.real_agreement u hu]
  return_to_germ := by
    have hcont : Continuous (fun x : ComplexSpace 1 => fun j => (c : ℂ) * x j) :=
      continuous_pi fun j => continuous_const.mul (continuous_apply j)
    simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp T.return_to_germ
  slow_jets := by
    intro j a ha haN
    have hfun : (fun u => ((c * T.real_reference u j : ℝ) : ℂ)) =
        fun u => (c : ℂ) * (T.real_reference u j : ℂ) := by
      funext u
      simp
    rw [hfun, realJet_complex_const_mul]
    simpa using (T.slow_jets j a ha haN).const_mul (c : ℂ)

private theorem lowerJetInterpolant_zero_of_zero_data
    {Q : OrdinaryInterpolationRequest 1 (0 : Space 1)}
    {D : OrdinaryInterpolationDatum Q} {c c₀ K : ℝ}
    (hc : 0 < c) (hch : |c * D.height| < Real.pi / 2)
    (hjet : ∀ a, D.jet a = 0) (htarget : D.target = 0)
    (L : LowerJetInterpolant Q D c c₀ K) :
    ∀ z, L.test.value z = 0 := by
  classical
  have hderiv : ∀ a, 0 < a → a ≤ Q.matchOrder → ∀ j : Fin 1,
      iteratedDeriv a
        (fun u => Hilbert16.ImplicitRoots.iRef D c c₀ L.coefficient 0 0 u j)
        D.anchor = 0 := by
    intro a ha ham j
    have hfun : (fun u : ℝ => interpolationInitial D c c₀ L.coefficient (u : ℂ) j) =
        fun u => (Hilbert16.ImplicitRoots.iRef D c c₀ L.coefficient 0 0 u j : ℂ) := by
      funext u
      calc
        interpolationInitial D c c₀ L.coefficient (u : ℂ) j =
            Hilbert16.ImplicitRoots.iFun D c c₀ L.coefficient 0 0 (u : ℂ) j := by
              exact congrFun
                (Hilbert16.ImplicitRoots.iFun_zero D c c₀ L.coefficient (u : ℂ)).symm j
        _ = (Hilbert16.ImplicitRoots.iRef D c c₀ L.coefficient 0 0 u j : ℂ) :=
          congrFun (Hilbert16.ImplicitRoots.iFun_ofReal D c c₀ L.coefficient 0 0 u) j
    have hmatch := L.initial_match a ham j
    rw [hfun, Hilbert16.ImplicitRoots.realJet_ofReal] at hmatch
    have hreal : iteratedDeriv a
        (fun u => Hilbert16.ImplicitRoots.iRef D c c₀ L.coefficient 0 0 u j)
        D.anchor = 0 := by
      apply Complex.ofReal_injective
      simpa [hjet a] using hmatch
    exact hreal
  have hcoeff : ∀ a, 0 < a → a ≤ Q.matchOrder → ∀ j : Fin 1,
      L.coefficient a j = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha ham j
      have hcenter := Hilbert16.ImplicitRoots.iteratedDeriv_iCentered
        D c c₀ L.coefficient 0 0 j ha.ne' 0
      simp [hjet] at hcenter
      have hsum :
          (∑ i ∈ Finset.range (Q.matchOrder + 1),
            if i = 0 then 0 else L.coefficient i j *
              iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) = 0 := by
        have hcenterZero :
            iteratedDeriv a (Hilbert16.ImplicitRoots.iCentered D c c₀ L.coefficient 0 0 j) 0 = 0 := by
          have h := hderiv a ha ham j
          rw [Hilbert16.ImplicitRoots.iRef_eq_centered,
            iteratedDeriv_comp_sub_const] at h
          simpa only [Function.comp_apply, sub_self] using h
        rw [hcenterZero] at hcenter
        exact hcenter.symm
      have hsum_eq :
          (∑ i ∈ Finset.range (Q.matchOrder + 1),
            if i = 0 then 0 else L.coefficient i j *
              iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) =
            L.coefficient a j *
              iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ a) 0 := by
        rw [Finset.sum_eq_single a]
        · simp [ha.ne']
        · intro i hi hia
          by_cases hi0 : i = 0
          · simp [hi0]
          · by_cases hlt : i < a
            · have hci := ih i hlt (by omega) (by omega) j
              simp [hi0, hci]
            · have hgt : a < i := by omega
              rw [(Hilbert16.ImplicitRoots.iteratedDeriv_basisR_zero c c₀ i).1 a hgt]
              simp [hi0]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by omega))).elim
      have hmul : L.coefficient a j *
          iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ a) 0 = 0 := by
        rw [← hsum_eq]
        exact hsum
      have hdiag : iteratedDeriv a
          (Hilbert16.ImplicitRoots.basisR c c₀ a) 0 ≠ 0 := by
        rw [(Hilbert16.ImplicitRoots.iteratedDeriv_basisR_zero c c₀ a).2]
        positivity
      exact (mul_eq_zero.mp hmul).resolve_right hdiag
  have hinitial (z : ℂ) (j : Fin 1) : interpolationInitial D c c₀ L.coefficient z j = 0 := by
    have hsum :
        (∑ a ∈ Finset.range (Q.matchOrder + 1),
          if a = 0 then 0 else (L.coefficient a j : ℂ) *
            interpolationBasis c c₀ D.anchor a z) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have hca := hcoeff a (Nat.pos_of_ne_zero ha0) (by simp at ha; omega) j
        simp [ha0, hca]
    simp [interpolationInitial, hjet 0, hsum]
  have hevenBasis :
      interpolationBasis c c₀ D.anchor
          (interpolationEven Q.lowerOrder) (interpolationPoint D) =
        (Hilbert16.ImplicitRoots.evenDen c c₀ D.height Q.lowerOrder : ℂ) := by
    rw [Hilbert16.ImplicitRoots.interpolationBasis_eq,
      Hilbert16.ImplicitRoots.interpolationPoint_sub,
      Hilbert16.ImplicitRoots.basisC_even_I]
  have hoddBasis :
      interpolationBasis c c₀ D.anchor
          (interpolationOdd Q.lowerOrder) (interpolationPoint D) =
        (Hilbert16.ImplicitRoots.oddDen c c₀ D.height Q.lowerOrder : ℂ) * Complex.I := by
    rw [Hilbert16.ImplicitRoots.interpolationBasis_eq,
      Hilbert16.ImplicitRoots.interpolationPoint_sub,
      Hilbert16.ImplicitRoots.basisC_odd_I]
  have hpoint : ∀ j : Fin 1,
      0 = (L.evenCorrection j : ℂ) *
          (Hilbert16.ImplicitRoots.evenDen c c₀ D.height Q.lowerOrder : ℂ) +
        (L.oddCorrection j : ℂ) *
          ((Hilbert16.ImplicitRoots.oddDen c c₀ D.height Q.lowerOrder : ℂ) * Complex.I) := by
    intro j
    have ht : L.test.value (interpolationPoint D) j = 0 := by
      simpa [htarget] using congrFun L.target j
    rw [L.formula, hinitial, hevenBasis, hoddBasis] at ht
    simpa using ht.symm
  have hevenDen : Hilbert16.ImplicitRoots.evenDen c c₀ D.height Q.lowerOrder ≠ 0 := by
    intro hzero
    have hbound := Hilbert16.ImplicitRoots.abs_evenDen_ge (c₀ := c₀) hc Q.lowerOrder hch
    rw [hzero, abs_zero] at hbound
    have hpos : 0 < (c * |D.height|) ^ interpolationEven Q.lowerOrder :=
      pow_pos (mul_pos hc (abs_pos.mpr D.height_ne)) _
    exact (not_le_of_gt hpos) hbound
  have hoddDen : Hilbert16.ImplicitRoots.oddDen c c₀ D.height Q.lowerOrder ≠ 0 := by
    intro hzero
    have hbound := Hilbert16.ImplicitRoots.abs_oddDen_ge (c₀ := c₀) hc Q.lowerOrder hch
    rw [hzero, abs_zero] at hbound
    have hpos : 0 < (c * |D.height|) ^ interpolationOdd Q.lowerOrder :=
      pow_pos (mul_pos hc (abs_pos.mpr D.height_ne)) _
    exact (not_le_of_gt hpos) hbound
  have hev : L.evenCorrection = 0 := by
    funext j
    have hr := congrArg Complex.re (hpoint j)
    have hmul : L.evenCorrection j *
        Hilbert16.ImplicitRoots.evenDen c c₀ D.height Q.lowerOrder = 0 := by
      simpa using hr
    exact (mul_eq_zero.mp hmul).resolve_right hevenDen
  have hod : L.oddCorrection = 0 := by
    funext j
    have hi := congrArg Complex.im (hpoint j)
    have hmul : L.oddCorrection j *
        Hilbert16.ImplicitRoots.oddDen c c₀ D.height Q.lowerOrder = 0 := by
      simpa using hi
    exact (mul_eq_zero.mp hmul).resolve_right hoddDen
  intro z
  funext j
  rw [L.formula z j, hinitial z j]
  simp [hev, hod]

private theorem lowerJetInterpolant_centered_jet
    {Q : OrdinaryInterpolationRequest 1 (0 : Space 1)}
    {D : OrdinaryInterpolationDatum Q} {c c₀ C : ℝ}
    (L : LowerJetInterpolant Q D c c₀ C) {a : ℕ}
    (ha : a ≠ 0) (ham : a ≤ Q.matchOrder) (j : Fin 1) :
    iteratedDeriv a
      (Hilbert16.ImplicitRoots.iCentered D c c₀ L.coefficient 0 0 j) 0 = D.jet a j := by
  have hfun : (fun u : ℝ => interpolationInitial D c c₀ L.coefficient (u : ℂ) j) =
      fun u => (Hilbert16.ImplicitRoots.iRef D c c₀ L.coefficient 0 0 u j : ℂ) := by
    funext u
    calc
      interpolationInitial D c c₀ L.coefficient (u : ℂ) j =
          Hilbert16.ImplicitRoots.iFun D c c₀ L.coefficient 0 0 (u : ℂ) j := by
            exact congrFun
              (Hilbert16.ImplicitRoots.iFun_zero D c c₀ L.coefficient (u : ℂ)) j |>.symm
      _ = (Hilbert16.ImplicitRoots.iRef D c c₀ L.coefficient 0 0 u j : ℂ) :=
        congrFun (Hilbert16.ImplicitRoots.iFun_ofReal D c c₀ L.coefficient 0 0 u) j
  have hmatch := L.initial_match a ham j
  rw [hfun, Hilbert16.ImplicitRoots.realJet_ofReal] at hmatch
  have hreal : iteratedDeriv a
      (fun u => Hilbert16.ImplicitRoots.iRef D c c₀ L.coefficient 0 0 u j) D.anchor =
        D.jet a j := by
    apply Complex.ofReal_injective
    simpa using hmatch
  rw [Hilbert16.ImplicitRoots.iRef_eq_centered,
    iteratedDeriv_comp_sub_const] at hreal
  simpa only [Function.comp_apply, sub_self] using hreal

private theorem lowerJetInterpolant_coeff_real_smul
    {Q : OrdinaryInterpolationRequest 1 (0 : Space 1)}
    {D D' : OrdinaryInterpolationDatum Q} {c c₀ C r : ℝ}
    (L : LowerJetInterpolant Q D c c₀ C) (L' : LowerJetInterpolant Q D' c c₀ C)
    (hjet : ∀ a j, D.jet a j = r * D'.jet a j) (hc : 0 < c)
    {a : ℕ} (ha : 0 < a) (ham : a ≤ Q.matchOrder) (j : Fin 1) :
    L.coefficient a j = r * L'.coefficient a j := by
  induction a using Nat.strong_induction_on generalizing j with
  | h a ih =>
      have hsumL :
          Finset.sum (Finset.range (Q.matchOrder + 1)) (fun i : ℕ =>
              if i = 0 then (0 : ℝ) else L.coefficient i j *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) =
            D.jet a j - iteratedDeriv a (Hilbert16.ImplicitRoots.bumpR c₀) 0 * D.jet 0 j := by
        have h := Hilbert16.ImplicitRoots.iteratedDeriv_iCentered D c c₀
          L.coefficient 0 0 j ha.ne' 0
        rw [lowerJetInterpolant_centered_jet L ha.ne' ham j] at h
        simp only [Hilbert16.ImplicitRoots.iCentered, Pi.zero_apply, sub_zero,
          zero_mul, add_zero] at h
        linarith
      have hsumR :
          Finset.sum (Finset.range (Q.matchOrder + 1)) (fun i : ℕ =>
              if i = 0 then (0 : ℝ) else L'.coefficient i j *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) =
            D'.jet a j - iteratedDeriv a (Hilbert16.ImplicitRoots.bumpR c₀) 0 * D'.jet 0 j := by
        have h := Hilbert16.ImplicitRoots.iteratedDeriv_iCentered D' c c₀
          L'.coefficient 0 0 j ha.ne' 0
        rw [lowerJetInterpolant_centered_jet L' ha.ne' ham j] at h
        simp only [Hilbert16.ImplicitRoots.iCentered, Pi.zero_apply, sub_zero,
          zero_mul, add_zero] at h
        linarith
      have hsumRel :
          (∑ i ∈ Finset.range (Q.matchOrder + 1),
              if i = 0 then (0 : ℝ) else L.coefficient i j *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) =
            r * (∑ i ∈ Finset.range (Q.matchOrder + 1),
              if i = 0 then (0 : ℝ) else L'.coefficient i j *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) := by
        rw [hsumL, hsumR, hjet a j, hjet 0 j]
        ring
      have hsumDiff :
          (∑ i ∈ Finset.range (Q.matchOrder + 1),
              if i = 0 then (0 : ℝ) else (L.coefficient i j - r * L'.coefficient i j) *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) = 0 := by
        calc
          _ = ∑ i ∈ Finset.range (Q.matchOrder + 1),
              ((if i = 0 then (0 : ℝ) else L.coefficient i j *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) -
               r * (if i = 0 then (0 : ℝ) else L'.coefficient i j *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  by_cases hi0 : i = 0
                  · simp [hi0]
                  · simp [hi0]
                    ring
          _ = (∑ i ∈ Finset.range (Q.matchOrder + 1),
              if i = 0 then (0 : ℝ) else L.coefficient i j *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) -
              r * (∑ i ∈ Finset.range (Q.matchOrder + 1),
                if i = 0 then (0 : ℝ) else L'.coefficient i j *
                  iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) := by
                  rw [Finset.sum_sub_distrib, Finset.mul_sum]
          _ = 0 := by rw [hsumRel]; ring
      have hsumEq :
          (∑ i ∈ Finset.range (Q.matchOrder + 1),
              if i = 0 then (0 : ℝ) else (L.coefficient i j - r * L'.coefficient i j) *
                iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ i) 0) =
            (L.coefficient a j - r * L'.coefficient a j) *
              iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ a) 0 := by
        rw [Finset.sum_eq_single a]
        · simp [ha.ne']
        · intro i hi hia
          by_cases hi0 : i = 0
          · simp [hi0]
          · by_cases hlt : i < a
            · have hci := ih i hlt (Nat.pos_of_ne_zero hi0) (by simp at hi; omega) j
              simp [hi0, hci]
            · have hgt : a < i := by omega
              rw [(Hilbert16.ImplicitRoots.iteratedDeriv_basisR_zero c c₀ i).1 a hgt]
              simp [hi0]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by omega))).elim
      have hmul : (L.coefficient a j - r * L'.coefficient a j) *
          iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ a) 0 = 0 := by
        rw [← hsumEq]
        exact hsumDiff
      have hdiag : iteratedDeriv a (Hilbert16.ImplicitRoots.basisR c c₀ a) 0 ≠ 0 := by
        rw [(Hilbert16.ImplicitRoots.iteratedDeriv_basisR_zero c c₀ a).2]
        positivity
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiag))

private theorem lowerJetInterpolant_value_real_smul
    {Q : OrdinaryInterpolationRequest 1 (0 : Space 1)}
    {D D' : OrdinaryInterpolationDatum Q} {c c₀ C r : ℝ}
    (L : LowerJetInterpolant Q D c c₀ C) (L' : LowerJetInterpolant Q D' c c₀ C)
    (hanchor : D.anchor = D'.anchor) (hheight : D.height = D'.height)
    (hjet : ∀ a j, D.jet a j = r * D'.jet a j)
    (htarget : ∀ j, D.target j = (r : ℂ) * D'.target j)
    (hc : 0 < c) (hch : |c * D.height| < Real.pi / 2) :
    ∀ z j, L.test.value z j = (r : ℂ) * L'.test.value z j := by
  have hcoeff : ∀ a, 0 < a → a ≤ Q.matchOrder → ∀ j,
      L.coefficient a j = r * L'.coefficient a j := by
    intro a ha ham j
    exact lowerJetInterpolant_coeff_real_smul L L' hjet hc (a := a) ha ham j
  have hinit : ∀ z j,
      interpolationInitial D c c₀ L.coefficient z j =
        (r : ℂ) * interpolationInitial D' c c₀ L'.coefficient z j := by
    intro z j
    unfold interpolationInitial
    have hsum :
        (∑ a ∈ Finset.range (Q.matchOrder + 1),
          if a = 0 then (0 : ℂ) else (L.coefficient a j : ℂ) *
            interpolationBasis c c₀ D.anchor a z) =
        (r : ℂ) * (∑ a ∈ Finset.range (Q.matchOrder + 1),
          if a = 0 then (0 : ℂ) else (L'.coefficient a j : ℂ) *
            interpolationBasis c c₀ D'.anchor a z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have hc' := hcoeff a (Nat.pos_of_ne_zero ha0) (by simp at ha; omega) j
        simp [ha0, hanchor, hc', Complex.ofReal_mul]
        ring
    rw [hanchor] at hsum
    simp only [Pi.zero_apply, sub_zero, zero_add, hanchor]
    rw [hjet 0 j]
    simp only [zero_add, zero_mul, Complex.ofReal_zero]
    push_cast
    calc
      _ = interpolationBump c₀ D'.anchor z * (r : ℂ) * (D'.jet 0 j : ℂ) +
          (r : ℂ) * (∑ a ∈ Finset.range (Q.matchOrder + 1),
            if a = 0 then (0 : ℂ) else (L'.coefficient a j : ℂ) *
              interpolationBasis c c₀ D'.anchor a z) := by
          rw [hsum]
          ring
      _ = (r : ℂ) * (interpolationBump c₀ D'.anchor z *
            (D'.jet 0 j : ℂ) +
          ∑ a ∈ Finset.range (Q.matchOrder + 1),
            if a = 0 then (0 : ℂ) else (L'.coefficient a j : ℂ) *
          interpolationBasis c c₀ D'.anchor a z) := by ring
  have hpoint : interpolationPoint D = interpolationPoint D' := by
    simp [interpolationPoint, hanchor, hheight]
  have hEvenSame (k : ℕ) :
      interpolationBasis c c₀ D.anchor k (interpolationPoint D) =
        interpolationBasis c c₀ D'.anchor k (interpolationPoint D') := by
    unfold Hilbert16.Blueprint.interpolationBasis
    rw [hanchor, hpoint]
  have hcorr : ∀ j : Fin 1,
      (L.evenCorrection j : ℂ) *
          interpolationBasis c c₀ D.anchor (interpolationEven Q.lowerOrder)
            (interpolationPoint D) +
        (L.oddCorrection j : ℂ) *
          interpolationBasis c c₀ D.anchor (interpolationOdd Q.lowerOrder)
            (interpolationPoint D) =
      (r : ℂ) * ((L'.evenCorrection j : ℂ) *
          interpolationBasis c c₀ D'.anchor (interpolationEven Q.lowerOrder)
            (interpolationPoint D') +
        (L'.oddCorrection j : ℂ) *
          interpolationBasis c c₀ D'.anchor (interpolationOdd Q.lowerOrder)
            (interpolationPoint D')) := by
    intro j
    have hL := congrFun L.target j
    rw [L.formula] at hL
    have hR := congrFun L'.target j
    rw [L'.formula] at hR
    rw [hinit (interpolationPoint D) j, htarget j] at hL
    simp_rw [hEvenSame (interpolationEven Q.lowerOrder),
      hEvenSame (interpolationOdd Q.lowerOrder), hpoint] at hL
    have hcalc : (L.evenCorrection j : ℂ) *
          interpolationBasis c c₀ D'.anchor (interpolationEven Q.lowerOrder)
            (interpolationPoint D') +
        (L.oddCorrection j : ℂ) *
          interpolationBasis c c₀ D'.anchor (interpolationOdd Q.lowerOrder)
            (interpolationPoint D') =
      (r : ℂ) * ((L'.evenCorrection j : ℂ) *
          interpolationBasis c c₀ D'.anchor (interpolationEven Q.lowerOrder)
            (interpolationPoint D') +
        (L'.oddCorrection j : ℂ) *
          interpolationBasis c c₀ D'.anchor (interpolationOdd Q.lowerOrder)
            (interpolationPoint D')) := by
      linear_combination hL - (r : ℂ) * hR
    have hconvert : (L.evenCorrection j : ℂ) *
          interpolationBasis c c₀ D.anchor (interpolationEven Q.lowerOrder)
            (interpolationPoint D) +
        (L.oddCorrection j : ℂ) *
          interpolationBasis c c₀ D.anchor (interpolationOdd Q.lowerOrder)
            (interpolationPoint D) =
      (L.evenCorrection j : ℂ) *
          interpolationBasis c c₀ D'.anchor (interpolationEven Q.lowerOrder)
            (interpolationPoint D') +
        (L.oddCorrection j : ℂ) *
          interpolationBasis c c₀ D'.anchor (interpolationOdd Q.lowerOrder)
            (interpolationPoint D') := by
      rw [hEvenSame (interpolationEven Q.lowerOrder),
        hEvenSame (interpolationOdd Q.lowerOrder)]
    exact hconvert.trans hcalc
  have hevenBasis :
      interpolationBasis c c₀ D.anchor (interpolationEven Q.lowerOrder)
          (interpolationPoint D) =
        (Hilbert16.ImplicitRoots.evenDen c c₀ D.height Q.lowerOrder : ℂ) := by
    rw [Hilbert16.ImplicitRoots.interpolationBasis_eq,
      Hilbert16.ImplicitRoots.interpolationPoint_sub,
      Hilbert16.ImplicitRoots.basisC_even_I]
  have hoddBasis :
      interpolationBasis c c₀ D.anchor (interpolationOdd Q.lowerOrder)
          (interpolationPoint D) =
        (Hilbert16.ImplicitRoots.oddDen c c₀ D.height Q.lowerOrder : ℂ) * Complex.I := by
    rw [Hilbert16.ImplicitRoots.interpolationBasis_eq,
      Hilbert16.ImplicitRoots.interpolationPoint_sub,
      Hilbert16.ImplicitRoots.basisC_odd_I]
  have hevenDen : Hilbert16.ImplicitRoots.evenDen c c₀ D.height Q.lowerOrder ≠ 0 := by
    intro hzero
    have hbound := Hilbert16.ImplicitRoots.abs_evenDen_ge (c₀ := c₀) hc Q.lowerOrder hch
    rw [hzero, abs_zero] at hbound
    have hpos : 0 < (c * |D.height|) ^ interpolationEven Q.lowerOrder :=
      pow_pos (mul_pos hc (abs_pos.mpr D.height_ne)) _
    exact (not_le_of_gt hpos) hbound
  have hoddDen : Hilbert16.ImplicitRoots.oddDen c c₀ D.height Q.lowerOrder ≠ 0 := by
    intro hzero
    have hbound := Hilbert16.ImplicitRoots.abs_oddDen_ge (c₀ := c₀) hc Q.lowerOrder hch
    rw [hzero, abs_zero] at hbound
    have hpos : 0 < (c * |D.height|) ^ interpolationOdd Q.lowerOrder :=
      pow_pos (mul_pos hc (abs_pos.mpr D.height_ne)) _
    exact (not_le_of_gt hpos) hbound
  have heven : ∀ j, L.evenCorrection j = r * L'.evenCorrection j := by
    intro j
    have hc' := hcorr j
    rw [← hanchor, ← hpoint, hevenBasis, hoddBasis] at hc'
    have h := congrArg Complex.re hc'
    have hmul : (L.evenCorrection j - r * L'.evenCorrection j) *
        Hilbert16.ImplicitRoots.evenDen c c₀ D.height Q.lowerOrder = 0 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
      nlinarith [h]
    have hzero := (mul_eq_zero.mp hmul).resolve_right hevenDen
    linarith
  have hodd : ∀ j, L.oddCorrection j = r * L'.oddCorrection j := by
    intro j
    have hc' := hcorr j
    rw [← hanchor, ← hpoint, hevenBasis, hoddBasis] at hc'
    have h := congrArg Complex.im hc'
    have hmul : (L.oddCorrection j - r * L'.oddCorrection j) *
        Hilbert16.ImplicitRoots.oddDen c c₀ D.height Q.lowerOrder = 0 := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
      nlinarith [h]
    have hzero := (mul_eq_zero.mp hmul).resolve_right hoddDen
    linarith
  intro z j
  rw [L.formula z j, L'.formula z j, hinit z j, heven j, hodd j, hanchor]
  push_cast
  ring

private theorem normalized_interpolant_value_norm_le_two
    {Q : OrdinaryInterpolationRequest 1 (0 : Space 1)}
    {D : OrdinaryInterpolationDatum Q} {c c₀ C eps : ℝ}
    (L : LowerJetInterpolant Q D c c₀ C)
    (heps : 0 < eps) (hjet0 : D.jet 0 0 = eps)
    (hjets : ∀ a, 0 < a → a ≤ Q.matchOrder → D.jet a 0 = 0)
    (hTarget : Q.targetError = 0) (hlower : Q.lowerOrder = 0) (herror : Q.errorOrder = 3)
    (hC : 0 ≤ C)
    (hc₀ : 0 < c₀) (hc₀c : c₀ ≤ c) (hcW : c * Q.width ≤ Real.pi / 8)
    (hc₀W : c₀ * Q.width ≤ 1 / 4)
    (hmargin : 2 * C * ((Q.matchOrder + 1) * c₀ + |D.height| / eps) ≤ 2 / 3)
    {z : ℂ} (hz : z ∈ interpolationStrip Q.width) :
    ‖(eps⁻¹ : ℂ) * L.test.value z 0‖ ≤ 2 := by
  have hDnorm : ‖D.jet 0‖ = eps := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg heps.le).2
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa [hjet0, Real.norm_eq_abs, abs_of_pos heps]
    · have h := norm_le_pi_norm (D.jet 0) (0 : Fin 1)
      simpa [hjet0, Real.norm_eq_abs, abs_of_pos heps] using h
  have hsize : Hilbert16.Blueprint.interpolationJetSize D = 0 := by
    unfold Hilbert16.Blueprint.interpolationJetSize
    apply Finset.sum_eq_zero
    intro a ha
    by_cases ha0 : a = 0
    · simp [ha0]
    · have hja : D.jet a = 0 := by
        ext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact hjets a (Nat.pos_of_ne_zero ha0) (by simp at ha; omega)
      simp [ha0, hja]
  let coeff : ℕ → Space 1 := fun a => if a = 0 then 0 else L.coefficient a
  have hcoeff : ∀ a ∈ Finset.range (Q.matchOrder + 1),
      ‖coeff a‖ ≤ C * (c₀ * eps) := by
    intro a ha
    by_cases ha0 : a = 0
    · simp [coeff, ha0]
      exact mul_nonneg hC (mul_nonneg hc₀.le heps.le)
    · have hca := L.coefficient_bound a (Nat.pos_of_ne_zero ha0) (by simp at ha; omega)
      calc
        ‖coeff a‖ = ‖L.coefficient a‖ := by simp [coeff, ha0]
        _ ≤ C * (c₀ * ‖D.jet 0 - (0 : Space 1)‖ +
            Hilbert16.Blueprint.interpolationJetSize D) := hca
        _ = C * (c₀ * eps) := by rw [sub_zero, hDnorm, hsize]; ring
  have hcorrection : ‖L.evenCorrection‖ + ‖L.oddCorrection‖ ≤ C * |D.height| := by
    have hp : Q.errorOrder - Q.lowerOrder - 2 = 1 := by rw [hlower, herror]
    simpa [hp, hTarget] using L.correction_bound
  have hsum : Hilbert16.ImplicitRoots.iSize Q coeff
      L.evenCorrection L.oddCorrection ≤
      C * ((Q.matchOrder + 1) * c₀ * eps + |D.height|) := by
    unfold Hilbert16.ImplicitRoots.iSize
    have hcoeffsum : (∑ a ∈ Finset.range (Q.matchOrder + 1), ‖coeff a‖) ≤
        (Q.matchOrder + 1 : ℝ) * (C * (c₀ * eps)) := by
      calc
        _ ≤ ∑ _a ∈ Finset.range (Q.matchOrder + 1), C * (c₀ * eps) :=
          Finset.sum_le_sum fun a ha => hcoeff a ha
        _ = _ := by simp [mul_assoc, mul_left_comm, mul_comm]
    nlinarith [hcoeffsum, hcorrection]
  have hzwidth : |z.im| < Q.width := by simpa [interpolationStrip] using hz
  have hstrip : c * |z.im| ≤ Real.pi / 4 := by
    calc
      c * |z.im| ≤ c * Q.width :=
        mul_le_mul_of_nonneg_left hzwidth.le (hc₀.le.trans hc₀c)
      _ ≤ Real.pi / 8 := hcW
      _ ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  have hbump : ‖Hilbert16.ImplicitRoots.bumpC c₀ (z - (D.anchor : ℂ))‖ ≤ 4 / 3 := by
    let w := (c₀ : ℂ) * (z - (D.anchor : ℂ))
    have him : |w.im| ≤ 1 / 4 := by
      have him' : w.im = c₀ * z.im := by simp [w]
      rw [him']
      calc
        |c₀ * z.im| = c₀ * |z.im| := by rw [abs_mul, abs_of_pos hc₀]
        _ ≤ c₀ * Q.width := mul_le_mul_of_nonneg_left hzwidth.le hc₀.le
        _ ≤ 1 / 4 := hc₀W
    have hcos : 31 / 32 ≤ Real.cos w.im := by
      have hs := Real.one_sub_sq_div_two_le_cos (x := w.im)
      have hy2 : w.im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        have hh := sq_le_sq₀ (by positivity : 0 ≤ |w.im|)
          (by positivity : 0 ≤ (1 / 4 : ℝ))
        simpa [sq_abs] using hh.mpr him
      nlinarith
    have hden : 3 / 4 ≤ Real.sinh w.re ^ 2 + Real.cos w.im ^ 2 := by
      have hcos2 : (31 / 32 : ℝ) ^ 2 ≤ Real.cos w.im ^ 2 := by
        nlinarith [sq_nonneg (Real.cos w.im - 31 / 32)]
      nlinarith [sq_nonneg (Real.sinh w.re)]
    have hpi : |w.im| < Real.pi / 2 := by
      exact lt_of_le_of_lt him (by nlinarith [Real.pi_gt_three])
    change ‖1 - Complex.tanh w ^ 2‖ ≤ 4 / 3
    rw [Hilbert16.ImplicitRoots.norm_one_sub_tanh_sq hpi]
    have hdenPos : 0 < Real.sinh w.re ^ 2 + Real.cos w.im ^ 2 := by linarith
    apply (div_le_iff₀ hdenPos).2
    nlinarith
  have happrox : ‖L.test.value z 0 -
      Hilbert16.ImplicitRoots.bumpC c₀ (z - (D.anchor : ℂ)) * (eps : ℂ)‖ ≤
      ‖Hilbert16.ImplicitRoots.bumpC c₀ (z - (D.anchor : ℂ))‖ *
        Hilbert16.ImplicitRoots.iSize Q coeff L.evenCorrection L.oddCorrection := by
    have hcoeffSumEq :
        (∑ a ∈ Finset.range (Q.matchOrder + 1),
          if a = 0 then (0 : ℂ) else (L.coefficient a 0 : ℂ) *
            Hilbert16.Blueprint.interpolationBasis c c₀ D.anchor a z) =
        (∑ a ∈ Finset.range (Q.matchOrder + 1),
          if a = 0 then (0 : ℂ) else (coeff a 0 : ℂ) *
            Hilbert16.Blueprint.interpolationBasis c c₀ D.anchor a z) := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases ha0 : a = 0 <;> simp [coeff, ha0]
    have hfun : L.test.value z 0 =
        Hilbert16.ImplicitRoots.iFun D c c₀ coeff L.evenCorrection L.oddCorrection z 0 := by
      rw [L.formula]
      simp only [Hilbert16.ImplicitRoots.iFun, Hilbert16.Blueprint.interpolationInitial]
      rw [hcoeffSumEq]
    rw [hfun]
    have h := Hilbert16.ImplicitRoots.norm_iFun_sub_le D hc₀.le hc₀c coeff
      L.evenCorrection L.oddCorrection 0 (z := z) hstrip
    simpa [Hilbert16.Blueprint.interpolationInitial, hjet0] using h
  have hnormeps : ‖(eps : ℂ)⁻¹‖ = eps⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heps]
  have hsumNonneg : 0 ≤
      Hilbert16.ImplicitRoots.iSize Q coeff L.evenCorrection L.oddCorrection :=
    Hilbert16.ImplicitRoots.iSize_nonneg Q coeff L.evenCorrection L.oddCorrection
  have hbase : ‖(eps : ℂ)⁻¹ *
      (Hilbert16.ImplicitRoots.bumpC c₀ (z - (D.anchor : ℂ)) * (eps : ℂ))‖ ≤ 4 / 3 := by
    rw [norm_mul, hnormeps, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos heps]
    calc
      eps⁻¹ * (‖Hilbert16.ImplicitRoots.bumpC c₀ (z - (D.anchor : ℂ))‖ * eps) ≤
          eps⁻¹ * ((4 / 3) * eps) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbump heps.le) (by positivity)
      _ = 4 / 3 := by field_simp
  have hrest : ‖(eps : ℂ)⁻¹ *
      (L.test.value z 0 - Hilbert16.ImplicitRoots.bumpC c₀
        (z - (D.anchor : ℂ)) * (eps : ℂ))‖ ≤
      2 * C * ((Q.matchOrder + 1) * c₀ + |D.height| / eps) := by
    rw [norm_mul, hnormeps]
    calc
      eps⁻¹ * ‖L.test.value z 0 -
          Hilbert16.ImplicitRoots.bumpC c₀ (z - (D.anchor : ℂ)) * (eps : ℂ)‖ ≤
        eps⁻¹ * (‖Hilbert16.ImplicitRoots.bumpC c₀ (z - (D.anchor : ℂ))‖ *
          Hilbert16.ImplicitRoots.iSize Q coeff L.evenCorrection L.oddCorrection) :=
          mul_le_mul_of_nonneg_left happrox (by positivity)
      _ ≤ eps⁻¹ * (2 *
          Hilbert16.ImplicitRoots.iSize Q coeff L.evenCorrection L.oddCorrection) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (hbump.trans (by norm_num)) hsumNonneg) (by positivity)
      _ ≤ eps⁻¹ * (2 * C * ((Q.matchOrder + 1) * c₀ * eps + |D.height|)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hsum]) (by positivity)
      _ = 2 * C * ((Q.matchOrder + 1) * c₀ + |D.height| / eps) := by
          field_simp
  have hsplit : L.test.value z 0 =
      Hilbert16.ImplicitRoots.bumpC c₀ (z - (D.anchor : ℂ)) * (eps : ℂ) +
        (L.test.value z 0 - Hilbert16.ImplicitRoots.bumpC c₀
          (z - (D.anchor : ℂ)) * (eps : ℂ)) := by ring
  calc
    ‖(eps : ℂ)⁻¹ * L.test.value z 0‖ =
        ‖(eps : ℂ)⁻¹ * (Hilbert16.ImplicitRoots.bumpC c₀
          (z - (D.anchor : ℂ)) * (eps : ℂ)) + (eps : ℂ)⁻¹ *
          (L.test.value z 0 - Hilbert16.ImplicitRoots.bumpC c₀
          (z - (D.anchor : ℂ)) * (eps : ℂ))‖ := by
            congr 1
            rw [hsplit]
            ring
    _ ≤ ‖(eps : ℂ)⁻¹ * (Hilbert16.ImplicitRoots.bumpC c₀
          (z - (D.anchor : ℂ)) * (eps : ℂ))‖ + ‖(eps : ℂ)⁻¹ *
          (L.test.value z 0 - Hilbert16.ImplicitRoots.bumpC c₀
            (z - (D.anchor : ℂ)) * (eps : ℂ))‖ := norm_add_le _ _
    _ ≤ 4 / 3 + 2 / 3 := add_le_add hbase (hrest.trans hmargin)
    _ = 2 := by norm_num

private theorem realTaylor_complex_const_mul (c : ℂ) (f : ℝ → ℂ) (N : ℕ)
    (u v : ℝ) :
    realTaylor N (fun x => c * f x) u v = c * realTaylor N f u v := by
  unfold realTaylor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [realJet_complex_const_mul]
  ring

private theorem selected_interpolants_taylor_bound {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    (hscale : S.scale ≤ 1) {ι : Type} {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs) (M : ℕ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ i j (u v : ℝ),
      (u : ℂ) + Complex.I * v ∈ (U.selected i).test.domain →
      ‖(U.selected i).test.value ((u : ℂ) + Complex.I * v) j -
        realTaylor M (fun w => ((U.selected i).test.real_reference w j : ℂ)) u v‖ ≤
          bound * |v| ^ (M + 1) := by
  obtain ⟨K, hK, hbound⟩ := higher_interpolation_bounds_proof n b Q S.scale S.constant
    S.scale_positive hscale S.constant_positive (by have h := S.pole_margin; linarith) (M + 1)
  refine ⟨K * S.radius, mul_pos hK S.radius_positive, ?_⟩
  intro i j u v huv
  let I := U.selected i
  let f : ℂ → ℂ := fun z => I.test.value z j
  have hf : AnalyticOnNhd ℂ f I.test.domain := by
    intro z hz
    exact ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
      (I.test.holomorphic z hz)
  have hv : |v| < Q.width := by
    rw [I.domain] at huv
    simpa [interpolationStrip] using huv
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ I.test.domain := by
    intro t ht
    rw [I.domain]
    change |((u : ℂ) + (t : ℂ) * (Complex.I * v)).im| < Q.width
    have him : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
    rw [him, abs_mul, abs_of_nonneg ht.1]
    nlinarith [ht.2, abs_nonneg v]
  have hR := Hilbert16.ImplicitRoots.norm_taylor_segment_le I.test.domain_open hf hseg M
    (B := K * S.radius) (by
      intro t ht
      have h := hbound (inputs.datum i) (inputs.bumpScale i) (inputs.bump_positive i)
        (inputs.bump_le i) I (M + 1) (by omega) le_rfl j _ (hseg t ht)
      have heq : complexPathJet (M + 1) (fun z => I.test.value z j) =
          iteratedDeriv (M + 1) f := by rw [iteratedDeriv_eq_iterate]; rfl
      rw [heq] at h
      exact h.trans (mul_le_mul_of_nonneg_left (inputs.amplitude_small i).le hK.le))
  have hsum : realTaylor M (fun w => (I.test.real_reference w j : ℂ)) u v =
      ∑ a ∈ Finset.range (M + 1), (Complex.I * v) ^ a / (a.factorial : ℂ) *
        iteratedDeriv a f (u : ℂ) := by
    unfold realTaylor
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    rw [I.real_jet_complex_jet j a u, iteratedDeriv_eq_iterate]
    rfl
  rw [hsum]
  have hfac : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  refine hR.trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (div_le_iff₀ (by positivity : 0 < (M.factorial : ℝ))).2
  exact le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg hK.le S.radius_positive.le) (pow_nonneg (abs_nonneg v) _)) hfac

/- Proof sketch. For targets whose ordinary coordinate satisfies the real linear
equations `M` (through the germ `0`), take the same initial anchor family as
`affine_source_uniform_anchor_production` (`oneScaleInitialAnchorFamily` with the
real anchor interpolants of the target ordinary values) and its selected states.
The interpolants are linear in the interpolated data with one scalar kernel for
all coordinates, so every value of each ordinary test satisfies the same real
linear equations; bounds, geometry and histories are those of the uniform
production. If the interpolation scheme is not linear in its data, replace the
ordinary interpolants by the scalar multiples of the target ordinary value and
extend the selected-state tree accordingly. -/
/-- The affine source produces its anchor families inside every real affine
ordinary subspace through the germ that contains the targets.
Source: 04-calculus.tex:34–77,210–241,704–794. -/
theorem affine_source_subspace_anchor_production
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (domain : C.realDomain = {x | 0 < x (Fin.natAdd 1 (0 : Fin 1))})
    (raw_coverage : ∀ sign label x, Nonempty (RepresentativeAt (C.raw sign label) () x))
    (raw_actual : ∀ sign label r x, x ∈ (C.raw sign label).domain r →
      (C.raw sign label).value r x =
        if label.2 = 0 then x (Fin.castAdd 1 (0 : Fin 1)) else 0)
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x,
      x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x =
        Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) :
    SubspaceAnchorProduction C
      (fun R => (buildInitialSourcePlan C R).toPlannedPacketRequest)
      (affineSourceAvailability C domain raw_coverage raw_actual background_zero
        logarithm_coverage logarithm_value nocutoffs) := by
  classical
  intro p M R T htargets
  let P := buildInitialSourcePlan C R
  obtain ⟨seed, G, horder, hweight, hepsilon, hbackground, hstrip⟩ :=
    oneScaleSourceGeometry (P.working.jetOrder + P.working.taylorOrder)
      P.working.minimumSideWeight P.working.minimumSideWeight_positive
      P.working.maximumJoinEpsilon P.working.maximumJoinEpsilon_positive 1 zero_lt_one
  let Qint := realAnchorInterpolationRequest P.working.ordinary
    P.working.jetOrder P.working.backstep P.working.backstep_nonnegative
  let S : OrdinaryInterpolationScheme Qint :=
    Classical.choice (Packages.ordinary_fixed_jet_interpolation_proof Qint)
  have hscale : S.scale ≤ 1 := by
    have hp := S.pole_margin
    change 2 * S.scale * 1 < Real.pi / 4 at hp
    nlinarith [Real.pi_lt_four]
  have hinterpolate {ι : Type} (anchor : ι → ℝ) (ordinary : ι → Space 1)
      (hroom : ∀ i, (fun j => (ordinary i j : ℂ)) ∈ P.working.ordinary.smaller)
      (hunit : ∀ i, ‖ordinary i‖ ≤ 1) :
      Nonempty (ControlledOrdinaryInterpolants
        (realAnchorInterpolationFamilyInput S anchor ordinary hroom hunit)) :=
    Packages.ordinary_interpolation_controlled_family_proof S
      (realAnchorInterpolationFamilyInput S anchor ordinary hroom hunit)
  have hconstant_cont : Continuous (fun x : ℝ => fun _ : Fin 1 => (x : ℂ)) :=
    continuous_pi fun _ => Complex.continuous_ofReal
  have hconstant_eventually : ∀ᶠ x : ℝ in 𝓝 0,
      (fun _ : Fin 1 => (x : ℂ)) ∈ P.working.ordinary.smaller :=
    hconstant_cont.continuousAt.preimage_mem_nhds
      (P.working.ordinary.smaller_open.mem_nhds P.working.ordinary.contains_germ)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hconstant_eventually
  let profileTarget : ℝ := δ / (2 * (1 + δ))
  have hprofileTarget : 0 < profileTarget := div_pos hδ (by positivity)
  have hprofileTarget_lt : profileTarget < δ := by
    dsimp [profileTarget]
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 + δ))]
    nlinarith
  have hprofileTarget_half : profileTarget ≤ 1 / 2 := by
    dsimp [profileTarget]
    rw [div_le_iff₀ (by positivity : 0 < 2 * (1 + δ))]
    nlinarith
  let profileOrdinary : Space 1 := fun _ => profileTarget
  have hprofileRoom : (fun j => (profileOrdinary j : ℂ)) ∈ P.working.ordinary.smaller := by
    have hball : profileTarget ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, Real.norm_eq_abs,
        abs_of_pos hprofileTarget]
      exact hprofileTarget_lt
    have h := hδball hball
    simpa [profileOrdinary] using h
  have hprofileTargetUnit : ‖(profileTarget : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hprofileTarget]
    exact hprofileTarget_half.trans (by norm_num)
  have hprofileUnit : ‖profileOrdinary‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
    intro j
    change ‖(profileTarget : ℝ)‖ ≤ 1
    exact hprofileTargetUnit
  let amplitude : ℝ := min S.scale (S.radius / 8)
  let rho : ℝ → ℝ := fun u => amplitude / (1 + |u|)
  have hden : Tendsto (fun i => 1 + |T.single_anchor i|) Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_left _ 1
      (tendsto_abs_atTop_atTop.comp T.single_anchor_diverges)
  have hrho : Tendsto (fun i => rho (T.single_anchor i)) Filter.atTop (𝓝 0) := by
    have h := hden.inv_tendsto_atTop.const_mul amplitude
    simpa [rho, div_eq_mul_inv] using h
  have hrangeLoss : Tendsto
      (fun i => 2 * S.constant *
        (3 * rho (T.single_anchor i) + rho (T.single_anchor i) / profileTarget))
      Filter.atTop (𝓝 0) := by
    have hsum := (hrho.const_mul 3).add (hrho.div_const profileTarget)
    convert hsum.const_mul (2 * S.constant) using 1 <;> ext i <;> ring
  have hsmallRho : ∀ᶠ i in Filter.atTop, rho (T.single_anchor i) < 1 / 4 :=
    hrho.eventually (isOpen_Iio.mem_nhds (by norm_num))
  have hsmallLoss : ∀ᶠ i in Filter.atTop,
      2 * S.constant * (3 * rho (T.single_anchor i) +
        rho (T.single_anchor i) / profileTarget) < 2 / 3 :=
    hrangeLoss.eventually (isOpen_Iio.mem_nhds (by norm_num))
  have hlate : ∀ᶠ i in Filter.atTop,
      G.commonStart < T.single_anchor i - P.working.backstep ∧
      Real.exp (Real.exp (T.single_anchor i)) = T.flag.scale i 0 := by
    filter_upwards [T.single_anchor_diverges.eventually
      (Filter.eventually_gt_atTop (G.commonStart + P.working.backstep)),
      T.single_anchor_free_eventually] with i hi hfree
    exact ⟨by linarith, hfree⟩
  obtain ⟨first, hfirst⟩ := Filter.eventually_atTop.mp
    (hlate.and (hsmallRho.and hsmallLoss))
  let index : ℕ → ℕ := fun i => i + first
  have hindex : StrictMono index := fun i j hij => Nat.add_lt_add_right hij first
  have htail : ∀ i, first ≤ index i := by intro i; dsimp [index]; omega
  let anchor : ℕ → ℝ := fun i => T.single_anchor (index i)
  let ordinary : ℕ → Space 1 := fun i j => T.point (index i) (Fin.castAdd 1 j)
  have hroom : ∀ i, (fun j => (ordinary i j : ℂ)) ∈ P.working.ordinary.smaller :=
    fun i => T.ordinary_range (index i)
  have hunit : ∀ i, ‖ordinary i‖ ≤ 1 :=
    fun i => T.initial_source_ordinary_unit P (index i)
  let inputs := realAnchorInterpolationFamilyInput S anchor ordinary hroom hunit
  obtain ⟨U⟩ := hinterpolate anchor ordinary hroom hunit
  let profileInputs := realAnchorInterpolationFamilyInput S anchor
    (fun _ => profileOrdinary) (fun _ => hprofileRoom) (fun _ => hprofileUnit)
  obtain ⟨profileInterpolants⟩ := hinterpolate anchor
    (fun _ => profileOrdinary) (fun _ => hprofileRoom) (fun _ => hprofileUnit)
  let scalar : ℕ → OrdinaryTest 1 (0 : Space 1) P.working.jetOrder := fun q =>
    scaleScalarOrdinaryTest (profileTarget⁻¹) (profileInterpolants.selected q).test
  have hfar : ∀ i, G.commonStart < (inputs.datum i).anchor - P.working.backstep :=
    fun i => (hfirst (index i) (htail i)).1.1
  let family := oneScaleAnchorPacketFamily seed G horder hweight hepsilon hstrip
    hbackground U hfar
  have evaluations : ∀ i, ∃ E : PacketEvaluation C (family.test i), E.coverageThreshold = ⟨[]⟩ := by
    intro i
    apply affineSourceBandEvaluation_covered C raw_coverage background_zero logarithm_coverage
      logarithm_value nocutoffs (family.test i)
    intro sign j l z hz
    exact hbackground sign j l z (oneScaleAnchorPacketTest_room_subset seed G horder hweight
      hepsilon hstrip (U.selected i) (hfar i) hz)
  choose evaluation threshold using evaluations
  let tests : IndependentAnchorTests T P.comparisons := by
    refine {
      subsequence := index
      strictMono := hindex
      family := family
      evaluation := evaluation
      coverage := ⟨⟨[]⟩, (fun _ he => by cases he), fun i _ hw =>
        (evaluation i).coverAtOfWindow (by rw [threshold i]; exact hw)⟩
      comparisons := ?_
      anchor_input := ?_
      anchor_room := fun i sign => (family.test i).root_anchor_room T.firstBand T.firstBand_zero sign
      anchor_lift := fun _ _ => Subsingleton.elim _ _
      anchors_far := ?_
      threshold_clockFree := ?_ }
    · rw [show P.comparisons = [] from rfl]
      intro e he
      cases he
    · intro i
      have hhit := oneScaleAnchorPacketTest_anchor seed G horder hweight hepsilon hstrip
        (U.selected i) (hfar i)
      refine hhit.trans ?_
      ext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simp only [Fin.append_left]
        rfl
      · have hl : l = 0 := Subsingleton.elim _ _
        subst l
        have hfree := (hfirst (index i) (htail i)).1.2.trans
          (T.affine_free_scale domain logarithm_value (index i))
        simpa only [Fin.append_right, realAnchorInterpolationFamilyInput_anchor] using
          congrArg Complex.ofReal hfree
    · intro e he
      change e ∈ oneScaleSourceThreshold.comparisons at he
      have he' : e = (.logarithm 0, 0) ∨ e = (.speed 0, 0) := by
        simpa [oneScaleSourceThreshold] using he
      have hanchor : Filter.Tendsto anchor Filter.atTop Filter.atTop :=
        T.single_anchor_diverges.comp hindex.tendsto_atTop
      rcases he' with rfl | rfl
      · change Filter.Tendsto (fun i => Real.exp (anchor i)) Filter.atTop Filter.atTop
        exact Real.tendsto_exp_atTop.comp hanchor
      · change Filter.Tendsto (fun i => deriv Real.exp (anchor i)) Filter.atTop Filter.atTop
        simpa only [Real.deriv_exp, Function.comp_def] using Real.tendsto_exp_atTop.comp hanchor
    · intro e he
      change e ∈ oneScaleSourceThreshold.comparisons at he
      have he' : e = (.logarithm 0, 0) ∨ e = (.speed 0, 0) := by
        simpa [oneScaleSourceThreshold] using he
      rcases he' with rfl | rfl <;> exact trivial
  let A : OneScaleAnchorFamily T P.comparisons := {
    tests := tests
    seed := seed
    geometry := G
    order := horder
    weight := hweight
    epsilon := hepsilon
    strip := hstrip
    background := hbackground
    scheme := S
    inputs := inputs
    selected := U
    far := hfar
    family := rfl }
  let I := A.tests
  have hgeom : ∀ q,
      (I.family.test q).geometry.sideWeight = A.geometry.sideWeight ∧
      (I.family.test q).geometry.polylogPower = A.geometry.polylogPower ∧
      (I.family.test q).geometry.bufferPower = A.geometry.bufferPower ∧
      (I.family.test q).geometry.epsilon = A.geometry.epsilon := by
    intro q
    rw [A.family]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hch : ∀ q, |S.scale * (inputs.datum q).height| < Real.pi / 2 := by
    intro q
    have hmargin := S.pole_margin
    change 2 * S.scale * 1 < Real.pi / 4 at hmargin
    have hradius := S.radius_small
    change S.radius < min (1 / 2) 1 at hradius
    have hheight : |(inputs.datum q).height| < 1 :=
      lt_trans (inputs.height_small q) (lt_of_lt_of_le hradius (min_le_right _ _))
    rw [abs_mul, abs_of_pos S.scale_positive]
    calc
      S.scale * |(inputs.datum q).height| < S.scale * 1 :=
        mul_lt_mul_of_pos_left hheight S.scale_positive
      _ < Real.pi / 2 := by nlinarith [Real.pi_pos]
  let ratio : ℕ → ℝ := fun q => ordinary q 0 / profileTarget
  have hjet : ∀ q a j, (inputs.datum q).jet a j = ratio q * (profileInputs.datum q).jet a j := by
    intro q a j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    by_cases ha : a = 0
    · subst a
      change ordinary q 0 = ratio q * profileTarget
      dsimp [ratio]
      exact (div_mul_cancel₀ _ hprofileTarget.ne').symm
    · simp [inputs, profileInputs, realAnchorInterpolationFamilyInput,
        realAnchorInterpolationDatum, profileOrdinary, ha]
  have htarget : ∀ q j, (inputs.datum q).target j =
      (ratio q : ℂ) * (profileInputs.datum q).target j := by
    intro q j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (ordinary q 0 : ℂ) = (ratio q : ℂ) * (profileTarget : ℂ)
    dsimp [ratio]
    push_cast
    field_simp [hprofileTarget.ne']
  have hvalue : ∀ q z, (U.selected q).test.value z 0 =
      (scalar q).value z 0 * (ordinary q 0 : ℂ) := by
    intro q z
    have hs := lowerJetInterpolant_value_real_smul (U.selected q)
      (profileInterpolants.selected q) (by rfl) (by rfl) (hjet q) (htarget q)
      S.scale_positive (hch q) z 0
    change (U.selected q).test.value z 0 =
      (ratio q : ℂ) * (profileInterpolants.selected q).test.value z 0 at hs
    dsimp [scalar, scaleScalarOrdinaryTest]
    change (U.selected q).test.value z 0 =
      ((profileTarget⁻¹ : ℝ) : ℂ) * (profileInterpolants.selected q).test.value z 0 *
        (ordinary q 0 : ℂ)
    rw [hs]
    dsimp [ratio]
    push_cast
    field_simp [hprofileTarget.ne']
  have hroom_domain : ∀ q sign j z,
      z ∈ ((I.family.test q).geometry.room sign j).domain →
        z ∈ (profileInterpolants.selected q).test.domain := by
    intro q sign j z hz
    have hz' := ((I.family.test q).room_ordinary_range hz).1
    have hsame : (I.family.test q).ordinary.domain = (U.selected q).test.domain := by
      rw [A.family]
      rfl
    rw [hsame, (U.selected q).domain] at hz'
    simpa [(profileInterpolants.selected q).domain] using hz'
  have hprofileStart : ∀ q, (scalar q).start ≤
      (I.family.test q).workingAnchor - P.working.backstep := by
    intro q
    have hanchor : (I.family.test q).workingAnchor = (profileInputs.datum q).anchor := by
      rw [A.family]
      rfl
    rw [hanchor]
    change (profileInterpolants.selected q).test.start ≤
      (profileInputs.datum q).anchor - P.working.backstep
    rw [(profileInterpolants.selected q).start]
    rfl
  have hprofileAnchor : ∀ q,
      (scalar q).value ((I.family.test q).workingAnchor : ℂ) 0 = 1 := by
    intro q
    have hanchor : (I.family.test q).workingAnchor = (profileInputs.datum q).anchor := by
      rw [A.family]
      rfl
    rw [hanchor]
    dsimp [scalar, scaleScalarOrdinaryTest]
    change ((profileTarget⁻¹ : ℝ) : ℂ) *
      (profileInterpolants.selected q).test.value
        ((profileInputs.datum q).anchor : ℂ) 0 = 1
    have hreal := congrFun (profileInterpolants.selected q).real_anchor_value 0
    rw [hreal]
    simp [profileInputs, realAnchorInterpolationFamilyInput,
      realAnchorInterpolationDatum, profileOrdinary]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hprofileTarget.ne')
  have hscaleWidth : S.scale * Qint.width ≤ Real.pi / 8 := by
    have hp := S.pole_margin
    change 2 * S.scale * 1 < Real.pi / 4 at hp
    have h := show S.scale < Real.pi / 8 by nlinarith [hp]
    simpa [Qint, realAnchorInterpolationRequest] using h.le
  let controlOrder := max P.working.jetOrder P.working.taylorOrder
  obtain ⟨V, realBound, hrealBound, htest, hjets⟩ :=
    completeOrdinarySourceFamily hscale profileInterpolants controlOrder
  obtain ⟨taylorBound, htaylorBound, htaylor⟩ :=
    selected_interpolants_taylor_bound hscale profileInterpolants controlOrder
  have hreference (q : ℕ) :
      (fun u : ℝ => ((scalar q).real_reference u 0 : ℂ)) =
        fun u => (profileTarget⁻¹ : ℂ) *
          ((profileInterpolants.selected q).test.real_reference u 0 : ℂ) := by
    funext u
    simp [scalar, scaleScalarOrdinaryTest]
  have htest_reference (q : ℕ) :
      (V.test q).real_reference = (profileInterpolants.selected q).test.real_reference := by
    rw [htest q]
    rfl
  have hinvNorm : ‖(profileTarget : ℂ)⁻¹‖ = profileTarget⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hprofileTarget]
  have hscaledJet (q : ℕ) (a : ℕ) (u : ℝ) :
      realJet a (fun v => ((scalar q).real_reference v 0 : ℂ)) u =
        (profileTarget⁻¹ : ℂ) * realJet a
          (fun v => ((profileInterpolants.selected q).test.real_reference v 0 : ℂ)) u := by
    rw [hreference q]
    exact congrFun (realJet_complex_const_mul (profileTarget⁻¹ : ℂ)
      (fun v => ((profileInterpolants.selected q).test.real_reference v 0 : ℂ)) a) u
  have hprofileControl : OrdinaryTaylorControlData scalar
      (fun q sign j => ((I.family.test q).geometry.room sign j).domain)
      (fun q => (I.family.test q).path.start) (fun q => (I.family.test q).workingAnchor)
      controlOrder := by
    let K := max realBound taylorBound
    let inv := profileTarget⁻¹
    refine {
      constant := inv * K
      constant_positive := mul_pos (inv_pos.mpr hprofileTarget) (lt_max_of_lt_left hrealBound)
      smallJets := fun _ => {
        value := fun u => inv * V.smallJetModulus u
        nonnegative := fun u => mul_nonneg (inv_pos.mpr hprofileTarget).le (V.modulus_nonnegative u)
        tends_zero := by
          simpa using V.modulus_zero.const_mul inv }
      real_jet_bound := ?_
      positive_jet_small := ?_
      comparison := ?_ }
    · intro q j a ha u hu hf
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hb := hjets q 0 a ha u
      rw [htest_reference q] at hb
      rw [hscaledJet q a u]
      have hn : ‖(profileTarget : ℂ)⁻¹ *
          realJet a (fun v => ((profileInterpolants.selected q).test.real_reference v 0 : ℂ)) u‖ =
          inv * ‖realJet a (fun v => ((profileInterpolants.selected q).test.real_reference v 0 : ℂ)) u‖ := by
        rw [norm_mul, hinvNorm]
      rw [hn]
      exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hprofileTarget).le).trans
        (mul_le_mul_of_nonneg_left (le_max_left realBound taylorBound)
          (inv_pos.mpr hprofileTarget).le)
    · intro _ q j a hpos ha u hu hf _
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hd : (u : ℂ) ∈ (V.test q).domain := by
        rw [htest q]
        simpa [scalar, scaleScalarOrdinaryTest, ControlledOrdinaryInterpolants.completeTest,
          LowerJetInterpolant.completeTest] using hu
      have hb := V.jet_bound q 0 a hpos ha u hd
      rw [htest_reference q] at hb
      rw [hscaledJet q a u]
      have hn : ‖(profileTarget : ℂ)⁻¹ *
          realJet a (fun v => ((profileInterpolants.selected q).test.real_reference v 0 : ℂ)) u‖ =
          inv * ‖realJet a (fun v => ((profileInterpolants.selected q).test.real_reference v 0 : ℂ)) u‖ := by
        rw [norm_mul, hinvNorm]
      rw [hn]
      exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hprofileTarget).le).trans
        (le_rfl)
    · intro q sign band j u v hz hf
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hz' := hroom_domain q sign band ((u : ℂ) + Complex.I * v) hz
      have hTaylor := realTaylor_complex_const_mul (profileTarget⁻¹ : ℂ)
        (fun w => ((profileInterpolants.selected q).test.real_reference w 0 : ℂ))
        controlOrder u v
      have hdiff : (scalar q).value ((u : ℂ) + Complex.I * v) 0 -
          realTaylor controlOrder (fun w => ((scalar q).real_reference w 0 : ℂ)) u v =
        (profileTarget⁻¹ : ℂ) * ((profileInterpolants.selected q).test.value
          ((u : ℂ) + Complex.I * v) 0 - realTaylor controlOrder
            (fun w => ((profileInterpolants.selected q).test.real_reference w 0 : ℂ)) u v) := by
        rw [hreference q, hTaylor]
        simp [scalar, scaleScalarOrdinaryTest]
        ring
      rw [hdiff, norm_mul]
      rw [hinvNorm]
      have hb := htaylor q 0 u v hz'
      calc
        inv * ‖(profileInterpolants.selected q).test.value ((u : ℂ) + Complex.I * v) 0 -
              realTaylor controlOrder
                (fun w => ((profileInterpolants.selected q).test.real_reference w 0 : ℂ)) u v‖ ≤
            inv * (taylorBound * |v| ^ (controlOrder + 1)) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.mpr hprofileTarget).le
        _ = (inv * taylorBound) * |v| ^ (controlOrder + 1) := by ring
        _ ≤ (inv * K) * |v| ^ (controlOrder + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right realBound taylorBound)
              (inv_pos.mpr hprofileTarget).le)
            (pow_nonneg (abs_nonneg v) _)
        _ = inv * K * |v| ^ (controlOrder + 1) := by ring
  have hprofile : OrdinaryAnchorProfileData I := {
    scalar := scalar
    scalar_taylor := by
      intro M
      obtain ⟨K, hK, bound⟩ := selectedInterpolants_ordinaryDerivativeTaylor
        profileInterpolants M _ (fun i sign j => by
          intro z hz
          exact hroom_domain i sign j z hz)
      refine ⟨profileTarget⁻¹ * K, mul_nonneg (inv_nonneg.mpr hprofileTarget.le) hK, ?_⟩
      intro i sign band j u v inside
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      obtain ⟨jets, comparison⟩ := bound i sign band 0 u v inside
      refine ⟨?_, ?_⟩
      · intro p positive order
        rw [hscaledJet, norm_mul]
        have invNorm : ‖(profileTarget⁻¹ : ℂ)‖ = profileTarget⁻¹ := by exact hinvNorm
        rw [invNorm]
        exact mul_le_mul_of_nonneg_left (jets p positive order) (inv_nonneg.mpr hprofileTarget.le)
      · intro q p order positive pq
        have hscalar : (fun y : ℝ => (scalar i).value ((u : ℂ) + Complex.I * y) 0) =
            fun y : ℝ => (profileTarget⁻¹ : ℂ) *
              (profileInterpolants.selected i).test.value ((u : ℂ) + Complex.I * y) 0 := by
          funext y
          simp [scalar, scaleScalarOrdinaryTest]
        let f := fun y : ℝ => (profileInterpolants.selected i).test.value
          ((u : ℂ) + Complex.I * y) 0
        let g := fun w : ℝ => ((profileInterpolants.selected i).test.real_reference w 0 : ℂ)
        let c : ℂ := profileTarget⁻¹
        have ht : realTaylor q (fun w : ℝ => ((scalar i).real_reference w 0 : ℂ)) u =
            fun y => c * realTaylor q g u y := by
          rw [hreference i]
          exact funext (realTaylor_complex_const_mul c g q u)
        change (fun y : ℝ => (scalar i).value ((u : ℂ) + Complex.I * y) 0) =
          (fun y => c * f y) at hscalar
        rw [hscalar, ht, realJet_complex_const_mul c f p,
          realJet_complex_const_mul c (realTaylor q g u) p, ← mul_sub, norm_mul]
        have invNorm : ‖(profileTarget⁻¹ : ℂ)‖ = profileTarget⁻¹ := by exact hinvNorm
        rw [invNorm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (comparison q p order positive pq)
          (inv_nonneg.mpr hprofileTarget.le)
    scalar_complex_jets := by
      have hbound := Hilbert16.InversePackets.selected_interpolant_profile_complex_jets
        profileInputs profileInterpolants (profileTarget⁻¹)
        (fun q sign j => ((I.family.test q).geometry.room sign j).domain)
        hroom_domain (P.working.jetOrder + 1) (by exact le_rfl)
      obtain ⟨D, hD, bound⟩ := hbound
      refine ⟨D, hD, fun a ha q sign j z hz _ => ?_⟩
      simpa only [scalar, scaleScalarOrdinaryTest] using bound a ha q sign j z hz
    scalar_deriv := ⟨|profileTarget⁻¹| * (S.constant * S.radius), fun q sign j z hz _ => by
        have h1 := deriv_const_mul_pi_le (profileTarget⁻¹)
          (profileInterpolants.selected q).test.value z
        have h2 := profileInterpolants.deriv_le q z (hroom_domain q sign j z hz)
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))⟩
    domain := by
      intro q sign j z hz
      have h := hroom_domain q sign j z hz
      simpa [scalar, scaleScalarOrdinaryTest] using h
    start := hprofileStart
    anchor := hprofileAnchor
    range := by
      intro q sign j z hz
      have hz' := hroom_domain q sign j z hz
      have hlateq := hfirst (index q) (htail q)
      have hmargin : 2 * S.constant *
          (3 * profileInputs.bumpScale q +
            |(profileInputs.datum q).height| / profileTarget) ≤ 2 / 3 := by
        have hheight : (profileInputs.datum q).height = profileInputs.bumpScale q := rfl
        rw [hheight, abs_of_pos (profileInputs.bump_positive q)]
        have hbump : profileInputs.bumpScale q = rho (T.single_anchor (index q)) := by
          simp [profileInputs, realAnchorInterpolationFamilyInput, rho, amplitude, anchor]
        rw [hbump]
        simpa [anchor] using hlateq.2.2.le
      have hjet0 : (profileInputs.datum q).jet 0 0 = profileTarget := by
        simp [profileInputs, realAnchorInterpolationFamilyInput,
          realAnchorInterpolationDatum, profileOrdinary]
      have hjets : ∀ a, 0 < a → a ≤ Qint.matchOrder →
          (profileInputs.datum q).jet a 0 = 0 := by
        intro a ha _
        simp [profileInputs, realAnchorInterpolationFamilyInput,
          realAnchorInterpolationDatum, ha.ne']
      have hmargin' : 2 * S.constant *
          ((Qint.matchOrder + 1) * profileInputs.bumpScale q +
            |(profileInputs.datum q).height| / profileTarget) ≤ 2 / 3 := by
        have hmatch : (Qint.matchOrder : ℝ) + 1 = 3 := by
          norm_num [Qint, realAnchorInterpolationRequest]
        rw [hmatch]
        exact hmargin
      have hsmall := hlateq.2.1
      have hc₀W : profileInputs.bumpScale q * Qint.width ≤ 1 / 4 := by
        have hb : profileInputs.bumpScale q < 1 / 4 := by
          have hbump : profileInputs.bumpScale q = rho (T.single_anchor (index q)) := by
            simp [profileInputs, realAnchorInterpolationFamilyInput, rho, amplitude, anchor]
          rw [hbump]
          simpa [anchor] using hsmall
        simpa [Qint, realAnchorInterpolationRequest] using hb.le
      have hzstrip : z ∈ interpolationStrip Qint.width := by
        rw [← (profileInterpolants.selected q).domain]
        exact hz'
      have hnorm := normalized_interpolant_value_norm_le_two
        (profileInterpolants.selected q) hprofileTarget hjet0 hjets
        (by rfl) (by rfl) (by rfl) S.constant_positive.le
        (profileInputs.bump_positive q) (profileInputs.bump_le q) hscaleWidth hc₀W
        hmargin' hzstrip
      simpa [scalar, scaleScalarOrdinaryTest, Complex.ofReal_inv] using hnorm
    values := by
      intro q z i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have hOrd : (I.family.test q).ordinary.value = (U.selected q).test.value := by
        rw [A.family]
        rfl
      have hp : ordinary q 0 = T.point (I.subsequence q) (Fin.castAdd 1 0) := rfl
      rw [hOrd, hvalue q z, hp]
      simp
    control := hprofileControl.mono (fun q => (I.family.test q).path_backstep) }
  have hordinary : ∀ q z,
      OrdinaryConstraint (0 : Space 1) M ((I.family.test q).ordinary.value z) := by
    by_cases hM : ∀ e, M e 0 = 0
    · intro q z e
      simp [hM]
    · push Not at hM
      obtain ⟨e₀, he₀⟩ := hM
      have htarget_zero : ∀ q, (fun j : Fin 1 =>
          T.point q (Fin.castAdd 1 j)) = 0 := by
        intro q
        have hconstraint := htargets q
        have hcoordinate : (M e₀ 0 : ℂ) *
            (T.point q (Fin.castAdd 1 (0 : Fin 1)) : ℂ) = 0 := by
          simpa [OrdinaryConstraint] using hconstraint e₀
        have hvalue : T.point q (Fin.castAdd 1 (0 : Fin 1)) = 0 := by
          have hcast : (M e₀ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he₀
          exact Complex.ofReal_injective ((mul_eq_zero.mp hcoordinate).resolve_left hcast)
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact hvalue
      have hordinary_zero : ∀ i, ordinary i = 0 := by
        intro i
        funext j
        exact congrFun (htarget_zero (index i)) j
      have hjet : ∀ i a, (inputs.datum i).jet a = 0 := by
        intro i a
        ext j
        simp [inputs, realAnchorInterpolationFamilyInput, realAnchorInterpolationDatum,
          hordinary_zero i]
      have htarget : ∀ i, (inputs.datum i).target = 0 := by
        intro i
        ext j
        simp [inputs, realAnchorInterpolationFamilyInput, realAnchorInterpolationDatum,
          hordinary_zero i]
      have hch : ∀ i, |S.scale * (inputs.datum i).height| < Real.pi / 2 := by
        intro i
        have hmargin := S.pole_margin
        change 2 * S.scale * 1 < Real.pi / 4 at hmargin
        have hradius := S.radius_small
        change S.radius < min (1 / 2) 1 at hradius
        have hheight : |(inputs.datum i).height| < 1 :=
          lt_trans (inputs.height_small i) (lt_of_lt_of_le hradius (min_le_right _ _))
        rw [abs_mul, abs_of_pos S.scale_positive]
        calc
          S.scale * |(inputs.datum i).height| < S.scale * 1 :=
            mul_lt_mul_of_pos_left hheight S.scale_positive
          _ < Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hzero : ∀ i z, (U.selected i).test.value z = 0 := by
        intro i z
        exact lowerJetInterpolant_zero_of_zero_data S.scale_positive (hch i)
          (hjet i) (htarget i) (U.selected i) z
      intro q z e
      have hzval : (I.family.test q).ordinary.value z = 0 := by
        change (U.selected q).test.value z = 0
        exact hzero q z
      simp [hzval]
  refine ⟨I, ⟨hprofile⟩, hordinary, ?_, ?_, ?_⟩
  · exact ⟨oneScaleAffineSourceBounds C 0 raw_coverage raw_actual background_zero
      P I⟩
  · exact ⟨{
      start := A.geometry.commonStart
      path_bound := fun q => le_max_of_le_left (I.family.test q).path_backstep
      polylogPower := A.geometry.polylogPower
      polylog_bound := fun q => le_of_eq (hgeom q).2.1
      bufferPower := A.geometry.bufferPower
      buffer_bound := fun q => le_of_eq (hgeom q).2.2.1
      sideWeight := A.geometry.sideWeight
      side_weight_bound := fun q => le_of_eq (hgeom q).1
      epsilon := A.geometry.epsilon
      epsilon_positive := A.geometry.epsilon_positive
      epsilon_fixed := fun q j => congr_fun (hgeom q).2.2.2 j
    }⟩
  · let history : ℕ → (affineSourceAvailability C domain raw_coverage raw_actual
      background_zero logarithm_coverage logarithm_value nocutoffs).History :=
        fun q => A.selectedState q
    refine ⟨history, ?_⟩
    intro q
    refine ⟨rfl, ?_, Subsingleton.elim _ _⟩
    exact heq_of_eq ((A.selectedState q).controlled_test ())


end Hilbert16.Blueprint
