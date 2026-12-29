import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
/-! # The common ordinary limiting germs of positive retested slots -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}

/-- For positive slots the common physical product and matched clocks
determine both exponent-zero coefficients.
Source: `04-calculus.tex:197–209,561–586,1121–1133`. -/
theorem SameStage.zero_coefficients {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare) (i : Fin (E.d + 1)) : p.zeroCoefficients i := by
  let f : PacketFormula (E.d + 1) E.n E.m E.k := .base i
  obtain ⟨U⟩ := limit_of_positive (E.slots i) (E.chain.rawReady.1.complex i) (E.chain.solverReady.2.1 i)
  obtain ⟨W⟩ := limit_of_positive (D.slots (p.slot i)) (D.chain.rawReady.1.complex (p.slot i))
    (D.chain.solverReady.2.1 (p.slot i))
  have readU : EqOn (E.slots i).value (PacketFormula.value E.slots f) (E.slots i).core.realDomain :=
    fun _ _ => rfl
  have readW : EqOn (D.slots (p.slot i)).value (PacketFormula.value D.slots (p.raise f))
      (D.slots (p.slot i)).core.realDomain := fun _ _ => rfl
  obtain ⟨rU, hrU, hU⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := E.anchors) U
    (E.chain.rawReady.2.2.1 i) readU
  obtain ⟨rW, hrW, hW⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) W
    (D.chain.rawReady.2.2.1 (p.slot i)) readW
  have limits := same.matched_ordinary_limits f hrU hrW hU hW
  intro sign
  change ((D.slots (p.slot i)).core.tree.array sign).coeff 0 =
    p.coefficientPullback (((E.slots i).core.tree.array sign).coeff 0)
  rw [U.zero_coefficient sign, W.zero_coefficient sign]
  apply Subtype.ext
  change ((fun t : Space D.n => (W.value t : ℂ)) : Germ (𝓝 D.b) ℂ) =
    ((fun t : Space D.n => (U.value (t ∘ p.ordinary) : ℂ)) : Germ (𝓝 D.b) ℂ)
  exact Germ.coe_eq.mpr (limits.mono fun _ eq => congrArg Complex.ofReal eq)

end Hilbert16.CleanRoom.ScheduledPreparedRetention
