import Hilbert16.AdditiveA.Pending.RetestClockKind
import Hilbert16.AdditiveA.Pending.RetestOrdinaryClock
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalDescent
import Hilbert16.AdditiveA.TerminalRetest
import Hilbert16.AdditiveB.Pending.TerminalOuterPrimary
import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.Pending.RetestBoundedArguments
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Packets realizing residual terminal arrays form a retestable library -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.AdditiveA

open Filter Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b}
  {D' : RealFlagCoordinates F' n' b'} {a : ℕ} {K : ScalarKernel a}
  {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
  {G : PrimitiveFlagMap (.additiveB S C) D} {G' : PrimitiveFlagMap (.additiveB S C) D'}

private theorem additiveB_terminal_retest (X : AdditiveATerminalData a)
    (R : PrimitiveRetest G G') (word : List (Fin a))
    (hG : AdditiveATerminalRegular X G word) (hG' : AdditiveATerminalRegular X G' word)
    (sign : Bool) :
    retestTransport R.toRetestCoordinates sign (additiveATerminalArray X G word sign) =
      additiveATerminalArray X G' word sign := by
  obtain ⟨r1, h1⟩ := additiveB_outer_primary G
  obtain ⟨r1', h1'⟩ := additiveB_outer_primary G'
  rcases h0 : G.clockExpression 0 with r | v
  · obtain ⟨r', h0'⟩ := (retest_clock_kind R 0).1 ⟨r, h0⟩
    have e : additiveATerminalArray X G word sign =
        germSum (X.largeGerm G word sign) (X.largeMonomial G) := by
      simp only [additiveATerminalArray, h0]
    have e' : additiveATerminalArray X G' word sign =
        germSum (X.largeGerm G' word sign) (X.largeMonomial G') := by
      simp only [additiveATerminalArray, h0']
    rw [e, e', retestTransport_germSum_weighted R.toRetestCoordinates sign
      (X.largeGerm G word sign) (X.largeGerm G' word sign) _
      (hG.large_summable r h0 sign) (fun p => retestTransport_flagConstant R.toRetestCoordinates sign
        (hG.large_analytic r h0 sign p) (hG'.large_analytic r' h0' sign p)
        (fun x hx => by simp only [retest_boundedArguments R x hx]))]
    congr 1
    funext p
    exact retestTransport_largeMonomial X R sign h0 h0' h1 h1'
      (hG.unit_summable 0 r h0) (hG.unit_summable 1 r1 h1) p
  · rcases h0' : G'.clockExpression 0 with r' | v'
    · obtain ⟨r, hr⟩ := (retest_clock_kind R 0).2 ⟨r', h0'⟩
      rw [h0] at hr
      cases hr
    · have e : additiveATerminalArray X G word sign =
          germSum (X.boundedGerm G v word sign) (X.boundedMonomial G) := by
        simp only [additiveATerminalArray, h0]
      have e' : additiveATerminalArray X G' word sign =
          germSum (X.boundedGerm G' v' word sign) (X.boundedMonomial G') := by
        simp only [additiveATerminalArray, h0']
      rw [e, e', retestTransport_germSum_weighted R.toRetestCoordinates sign
        (X.boundedGerm G v word sign) (X.boundedGerm G' v' word sign) _
        (hG.bounded_summable v h0 sign) (fun p => retestTransport_flagConstant R.toRetestCoordinates sign
          (hG.bounded_analytic v h0 sign p) (hG'.bounded_analytic v' h0' sign p)
          (fun x hx => by
            simp only [retest_boundedArguments R x hx, retest_ordinary_clock R 0 h0 h0' x hx]))]
      congr 1
      funext p
      exact retestTransport_boundedMonomial X R sign h0 h0' h1 h1'
        (hG.unit_summable 1 r1 h1) p

private theorem additiveB_terminal_descent (X : AdditiveATerminalData a)
    (R : PrimitiveRetest G G') (word : List (Fin a))
    (P : PrimitivePacketConstruction G word) (P' : PrimitivePacketConstruction G' word)
    (hP : P.core.tree.array = additiveATerminalArray X G word)
    (hP' : P'.core.tree.array = additiveATerminalArray X G' word)
    (hG : AdditiveATerminalRegular X G word) (hG' : AdditiveATerminalRegular X G' word) :
    Nonempty (PrimitiveRetestDiagram R P P') :=
  ⟨{ Context := Unit
     sourceContext := ()
     targetContext := ()
     extraction := retestTaylor R.toRetestCoordinates P.core.tree.array
     insertion_identity := rfl
     ordinary_identity := rfl
     increments_identity := fun _ _ _ => rfl
     coefficient_identity := fun sign ν => by
       rw [retestTaylor_apply_germ, hP, hP', additiveB_terminal_retest X R word hG hG' sign] }⟩

/- Proof sketch. Port of `Hilbert16.AdditiveA.nonempty_additiveA_library`
(`AdditiveA/TerminalRetest.lean:170`) together with `additiveA_terminal_retest` (:104) and
`additiveA_terminal_descent` (:151), replacing `.additiveA S C` by `.additiveB S C` and
`additiveA_outer_primary` by `additiveB_outer_primary`. The other ingredients
(`retest_clock_kind`, `retestTransport_germSum_weighted`, `retestTransport_flagConstant`,
`retest_boundedArguments`, `retest_ordinary_clock`, `retestTransport_largeMonomial`,
`retestTransport_boundedMonomial`, `retestTaylor`) are independent of the model. -/
/-- Packets realizing regular terminal arrays on every admitted flag chart of a residual
certificate form a retestable primitive library. Source: `06-additive.tex:1713–1748`;
`08-mixed.tex:1426–1469`. -/
theorem nonempty_additiveB_library {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    {C : AdditiveBCertificate K S} (X : AdditiveATerminalData a)
    (h : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n) (D : RealFlagCoordinates F n b)
      (G : PrimitiveFlagMap (.additiveB S C) D) (word : List (Fin a)),
      AdditiveATerminalRegular X G word ∧ ChartFramed G word (additiveATerminalArray X G word) ∧
        LocalElimination.PrimitiveSource.PrimitiveArrayControlledFamilyEstimates
          G word (additiveATerminalArray X G word) ∧
        ∃ P : PrimitivePacketConstruction G word, P.core.tree.array = additiveATerminalArray X G word) :
    Nonempty (RetestablePrimitiveLibrary (.additiveB S C)) := by
  choose hreg hF controlled P hP using h
  exact ⟨{ packet := P
           descent := fun m n k m' n' k' F F' b b' D D' G G' R word =>
             additiveB_terminal_descent X R word _ _ (hP m n k F b D G word)
               (hP m' n' k' F' b' D' G' word) (hreg m n k F b D G word)
               (hreg m' n' k' F' b' D' G' word)
           chart_frame := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact hF m n k F b D G word
           controlled_family_estimates := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact controlled m n k F b D G word }⟩

end Hilbert16.AdditiveB
