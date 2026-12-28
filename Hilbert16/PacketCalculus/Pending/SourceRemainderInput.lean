import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyInputSourceRemainders
import Hilbert16.PacketCalculus.Pending.PolyInputTerminalSourceRemainders
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Input controls over the actual recursive source list -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:46–53,291–309.
Join polyInputSource_remainder_bound and polyInputTerminalSource_remainder_bound's
thresholds and add their nonnegative constants. Nonterminal field: unfold the
source remainder wrapper and apply polySubNonterminalTransitionRemainderJet_input_eq
at the tuple's own prefix/budget (child labels by source_child_prefixes, hz.1 for
weights), then the nonterminal input bound. Terminal field: it is exactly the
conclusion of polyInputTerminalSource_remainder_bound; do not rewrite it to raw
leaf jets of the prepared input, whose domains are requested only at the input
transition's own terms. Keep the SAME parent preparation and the source tuple's
exact prefix/budget throughout.
-/
/-- The actual transported input remainders supply the input case of the
recursive source-control invariant.
Source: 04-calculus.tex:46–53,291–309. -/
theorem polySourceRemainderControl_input (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (e : Fin s) :
    Nonempty (PolySourceRemainderControl A p hsrc A_base E_base B_base (.input e)) := by
  classical
  obtain ⟨Hn, Dn, hDn, hprovn, hn⟩ :=
    polyInputSource_remainder_bound A p hsrc A_base E_base B_base K hG hside
  obtain ⟨Ht, Dt, hDt, hprovt, ht⟩ :=
    polyInputTerminalSource_remainder_bound A p hsrc A_base E_base B_base K hG hside
  let H : RateThreshold m := ⟨Hn.comparisons ++ Ht.comparisons⟩
  let D : ℝ := Dn + Dt
  have hD : 0 ≤ D := add_nonneg hDn hDt
  have hprov : ∀ x ∈ H.comparisons,
      ∃ u ∈ A_base.threshold.comparisons, x.1 = u.1 := by
    intro x hx
    change x ∈ Hn.comparisons ++ Ht.comparisons at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hprovn x hx
    · exact hprovt x hx
  refine ⟨{
    threshold := H
    constant := D
    constant_nonnegative := hD
    exponents := hprov
    nonterminal := ?_
    terminal := ?_
  }⟩
  · intro t ht0 hj α M hq i word hw z hz hreadyBase hready
    have hreadyN : Hn.Ready (A_base.test i).path z.re := by
      intro x hx
      exact hready x (List.mem_append_left _ hx)
    have hinput := hn t ht0 hj e α M hq i word hw z hz hreadyBase hreadyN
    let tin : TransitionRequest m := ⟨t.sign, t.band, α, M⟩
    have htransport :=
      polySubNonterminalTransitionRemainderJet_input_eq
        A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) tin hj e
        (source_parent_prefixes A.toPacketTuple p R t ht0 (.input e) α M hq)
        (source_child_prefixes A.toPacketTuple p R t ht0 (.input e) α M hq)
        word hz.1
    change _ ≤ D * Real.exp (-M *
      (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)
    rw [polySourceNonterminalRemainderJet, htransport]
    calc
      _ ≤ Dn * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := hinput
      _ ≤ D * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [D]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDt)
          (Real.exp_nonneg _)
  · intro t ht0 hlast α M hq i word hw z hz hreadyBase hready
    have hreadyT : Ht.Ready (A_base.test i).path z.re := by
      intro x hx
      exact hready x (List.mem_append_right _ hx)
    have hinput := ht t ht0 hlast e α M hq i word hw z hz hreadyBase hreadyT
    calc
      ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht0 hlast (.input e)
          α M hq word z‖ ≤ Dt * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := hinput
      _ ≤ D * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [D]
        exact mul_le_mul_of_nonneg_right (by
          have h := add_le_add_right hDn Dt
          simpa using h) (Real.exp_nonneg _)

end Hilbert16.PacketCalculus.SourceAlgebra
