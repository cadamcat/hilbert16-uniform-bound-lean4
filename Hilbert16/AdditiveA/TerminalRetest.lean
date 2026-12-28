import Hilbert16.AdditiveA.Pending.GrowthTransport
import Hilbert16.AdditiveA.Pending.RetestClockKind
import Hilbert16.AdditiveA.Pending.RetestOrdinaryClock
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalDescent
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
import Hilbert16.OneRateLayers.ExtractedDescent
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.Pending.RetestBoundedArguments
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Retest diagrams of the additive terminal arrays

The finite Taylor transport along a retest carries the terminal array of the
old flag substitution, built from fixed coefficient data, to the terminal
array of the new substitution on both lateral signs. Packets realizing the
terminal arrays therefore have actual primitive descent diagrams, and packets
realizing them on every admitted chart form a retestable library.

Source: `06-additive.tex:1713–1748`; `08-mixed.tex:1426–1469`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}
  {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'}

/-- The transport of the exact charge shift. -/
theorem retestTransport_formalCharge (R : PrimitiveRetest A A') (sign : Bool)
    {r1 : Fin A.primaryCount} {r1' : Fin A'.primaryCount} (h1 : A.clockExpression 1 = .primary r1)
    (h1' : A'.clockExpression 1 = .primary r1')
    (hgrowth : retestTransport R.toRetestCoordinates sign (formalGrowth D (A.clockExpression 0)) =
      formalGrowth D' (A'.clockExpression 0)) :
    retestTransport R.toRetestCoordinates sign (formalCharge A) = formalCharge A' := by
  unfold formalCharge
  rw [retestTransport_mul, retestTransport_formalDecay R sign 1 h1 h1', hgrowth]

/-- The transport of the monomials of a large inner clock. -/
theorem retestTransport_largeMonomial (X : AdditiveATerminalData a) (R : PrimitiveRetest A A')
    (sign : Bool) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    {r1 : Fin A.primaryCount} {r1' : Fin A'.primaryCount}
    (h0 : A.clockExpression 0 = .primary r) (h0' : A'.clockExpression 0 = .primary r')
    (h1 : A.clockExpression 1 = .primary r1) (h1' : A'.clockExpression 1 = .primary r1')
    (hΘ0 : ArraySummable fun i : ℕ => primaryUnitPart D (A.primary r) ^ i)
    (hΘ1 : ArraySummable fun i : ℕ => primaryUnitPart D (A.primary r1) ^ i)
    (p : ℕ × (ℤ × ℤ × ℕ × ℕ) × (Fin 7 → ℕ)) :
    retestTransport R.toRetestCoordinates sign (X.largeMonomial A p) = X.largeMonomial A' p := by
  have hq : ∀ α, retestTransportHom R.toRetestCoordinates sign
      (formalClockPower D α (A.clockExpression 0)) = formalClockPower D' α (A'.clockExpression 0) :=
    fun α => retestTransport_formalClockPower_primary R sign 0 h0 h0' α hΘ0
  have hQ : ∀ α, retestTransportHom R.toRetestCoordinates sign
      (formalClockPower D α (A.clockExpression 1)) = formalClockPower D' α (A'.clockExpression 1) :=
    fun α => retestTransport_formalClockPower_primary R sign 1 h1 h1' α hΘ1
  have hlq : retestTransportHom R.toRetestCoordinates sign (formalClockLog D (A.clockExpression 0)) =
      formalClockLog D' (A'.clockExpression 0) :=
    retestTransport_formalClockLog_primary R sign 0 h0 h0' hΘ0
  have hlQ : retestTransportHom R.toRetestCoordinates sign (formalClockLog D (A.clockExpression 1)) =
      formalClockLog D' (A'.clockExpression 1) :=
    retestTransport_formalClockLog_primary R sign 1 h1 h1' hΘ1
  have hP : retestTransportHom R.toRetestCoordinates sign (formalCharge A) = formalCharge A' :=
    retestTransport_formalCharge R sign h1 h1' (retestTransport_formalGrowth R sign 0 h0 h0')
  have hg : ∀ g, retestTransportHom R.toRetestCoordinates sign (X.largeGenerator A g) =
      X.largeGenerator A' g := by
    intro g
    fin_cases g <;>
      simp [AdditiveATerminalData.largeGenerator, AdditiveATerminalData.innerPower,
        AdditiveATerminalData.outerPower, map_mul, map_sub, hq, hQ, hlq, hlQ]
  rw [← retestTransportHom_apply]
  simp only [AdditiveATerminalData.largeMonomial, AdditiveATerminalData.innerPower,
    AdditiveATerminalData.outerPower, map_mul, map_pow, map_prod, hq, hQ, hlq, hlQ, hP, hg]

/-- The transport of the monomials of a bounded inner clock. -/
theorem retestTransport_boundedMonomial (X : AdditiveATerminalData a) (R : PrimitiveRetest A A')
    (sign : Bool) {v : BoundedOrdinaryInput D.ordinaryDomain}
    {v' : BoundedOrdinaryInput D'.ordinaryDomain}
    {r1 : Fin A.primaryCount} {r1' : Fin A'.primaryCount}
    (h0 : A.clockExpression 0 = .ordinary v) (h0' : A'.clockExpression 0 = .ordinary v')
    (h1 : A.clockExpression 1 = .primary r1) (h1' : A'.clockExpression 1 = .primary r1')
    (hΘ1 : ArraySummable fun i : ℕ => primaryUnitPart D (A.primary r1) ^ i)
    (p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ)) :
    retestTransport R.toRetestCoordinates sign (X.boundedMonomial A p) = X.boundedMonomial A' p := by
  have hQ : ∀ α, retestTransportHom R.toRetestCoordinates sign
      (formalClockPower D α (A.clockExpression 1)) = formalClockPower D' α (A'.clockExpression 1) :=
    fun α => retestTransport_formalClockPower_primary R sign 1 h1 h1' α hΘ1
  have hlQ : retestTransportHom R.toRetestCoordinates sign (formalClockLog D (A.clockExpression 1)) =
      formalClockLog D' (A'.clockExpression 1) :=
    retestTransport_formalClockLog_primary R sign 1 h1 h1' hΘ1
  have hP : retestTransportHom R.toRetestCoordinates sign (formalCharge A) = formalCharge A' :=
    retestTransport_formalCharge R sign h1 h1' (retestTransport_formalGrowth_ordinary R sign 0 h0 h0')
  have hg : ∀ g, retestTransportHom R.toRetestCoordinates sign (X.boundedGenerator A g) =
      X.boundedGenerator A' g := by
    intro g
    fin_cases g <;>
      simp [AdditiveATerminalData.boundedGenerator, AdditiveATerminalData.outerPower, map_mul, hQ, hlQ]
  rw [← retestTransportHom_apply]
  simp only [AdditiveATerminalData.boundedMonomial, AdditiveATerminalData.outerPower, map_mul, map_pow,
    map_prod, hQ, hlQ, hP, hg]

variable {S : AdditiveASpec} {C : AdditiveACertificate K S}
  {G : PrimitiveFlagMap (.additiveA S C) D} {G' : PrimitiveFlagMap (.additiveA S C) D'}

/-- Coefficient descent of the additive terminal arrays: the finite Taylor
transport along a retest of the old terminal array is the new terminal array,
on both lateral signs. Source: `06-additive.tex:1713–1748`. -/
theorem additiveA_terminal_retest (X : AdditiveATerminalData a) (R : PrimitiveRetest G G')
    (word : List (Fin a)) (hG : AdditiveATerminalRegular X G word)
    (hG' : AdditiveATerminalRegular X G' word) (sign : Bool) :
    retestTransport R.toRetestCoordinates sign (additiveATerminalArray X G word sign) =
      additiveATerminalArray X G' word sign := by
  obtain ⟨r1, h1⟩ := additiveA_outer_primary G
  obtain ⟨r1', h1'⟩ := additiveA_outer_primary G'
  rcases h0 : G.clockExpression 0 with r | v
  · obtain ⟨r', h0'⟩ := (retest_clock_kind R 0).1 ⟨r, h0⟩
    have e : additiveATerminalArray X G word sign =
        germSum (X.largeGerm G word sign) (X.largeMonomial G) := by
      simp only [additiveATerminalArray, h0]
    have e' : additiveATerminalArray X G' word sign =
        germSum (X.largeGerm G' word sign) (X.largeMonomial G') := by
      simp only [additiveATerminalArray, h0']
    rw [e, e', retestTransport_germSum_weighted R.toRetestCoordinates sign (X.largeGerm G word sign)
      (X.largeGerm G' word sign) _
      (hG.large_summable r h0 sign) (fun p => retestTransport_flagConstant R.toRetestCoordinates sign
        (hG.large_analytic r h0 sign p) (hG'.large_analytic r' h0' sign p)
        (fun x hx => by simp only [retest_boundedArguments R x hx]))]
    congr 1
    funext p
    exact retestTransport_largeMonomial X R sign h0 h0' h1 h1' (hG.unit_summable 0 r h0)
      (hG.unit_summable 1 r1 h1) p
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
      exact retestTransport_boundedMonomial X R sign h0 h0' h1 h1' (hG.unit_summable 1 r1 h1) p

/-- Packets realizing the terminal arrays have actual primitive descent
diagrams: the finite Taylor extraction with the retest's insertion, ordinary
map and increments. Source: `06-additive.tex:1713–1748`; `08-mixed.tex:1426–1469`. -/
theorem additiveA_terminal_descent (X : AdditiveATerminalData a) (R : PrimitiveRetest G G')
    (word : List (Fin a)) (P : PrimitivePacketConstruction G word)
    (P' : PrimitivePacketConstruction G' word)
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
       rw [retestTaylor_apply_germ, hP, hP', additiveA_terminal_retest X R word hG hG' sign] }⟩

/-- Packets realizing regular terminal arrays on every admitted flag chart form a
retestable primitive library. -/
theorem nonempty_additiveA_library (X : AdditiveATerminalData a)
    (h : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n) (D : RealFlagCoordinates F n b)
      (G : PrimitiveFlagMap (.additiveA S C) D) (word : List (Fin a)),
      AdditiveATerminalRegular X G word ∧ ChartFramed G word (additiveATerminalArray X G word) ∧
        LocalElimination.PrimitiveSource.PrimitiveArrayControlledFamilyEstimates
          G word (additiveATerminalArray X G word) ∧
        ∃ P : PrimitivePacketConstruction G word, P.core.tree.array = additiveATerminalArray X G word) :
    Nonempty (RetestablePrimitiveLibrary (.additiveA S C)) := by
  choose hreg hF controlled P hP using h
  exact ⟨{ packet := P
           descent := fun m n k m' n' k' F F' b b' D D' G G' R word =>
             additiveA_terminal_descent X R word _ _ (hP m n k F b D G word)
               (hP m' n' k' F' b' D' G' word) (hreg m n k F b D G word)
               (hreg m' n' k' F' b' D' G' word)
           chart_frame := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact hF m n k F b D G word
           controlled_family_estimates := fun m n k F b D G word => by
             rw [hP m n k F b D G word]
             exact controlled m n k F b D G word }⟩

end Hilbert16.AdditiveA
