import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The tracked value of an independent repeated derivative

A positive derivative field with its own cofinal real room gives
the limiting ordinary coefficient on every tracked regime.
Source: `04-calculus.tex:197–205,356–402,561–586`,
`05-elimination.tex:319–328`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T Tag : Type} {m n k M N K d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The selected positive derivative field reads its fixed ordinary
limit along every tracked sequence of admitted inputs. -/
theorem derivative_power_tracking (i : Fin (d+1)) (z : Fin N) (g : Space N → ℝ)
    (an : AnalyticAt ℝ g c) (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (p : ℕ) {x : ℕ → Space (N+K)} {s : ℕ → ℕ}
    (track : Tracks B.point c x s) (inside : ∀ᶠ a in atTop, x a ∈ (Y 0).core.realDomain) :
    Tendsto (fun a => H.value ((PacketFormula.deriv z)^[p] (.base i)) (x a)) atTop
      (𝓝 (ambientJet (List.replicate p z) g c)) := by
  obtain ⟨Q,law,pos,cut,value,read⟩ := H.derivative_power_field i z g an coeff p
  obtain ⟨limit⟩ := limit_of_positive Q law pos
  let v := H.value ((PacketFormula.deriv z)^[p] (.base i))
  have every (W : PacketRegimeWitness (Y 0).core) :
      Tendsto (fun a => v (W.point a)) atTop (𝓝 (ambientJet (List.replicate p z) g c)) := by
    have bound := limit_at_anchors (P := Y 0) (A := W) cut limit true
    rw [read true] at bound
    change Tendsto _ _ (𝓝 (ambientJet (List.replicate p z) g c : ℂ)) at bound
    refine ((Complex.continuous_re.tendsto _).comp bound).congr' ?_
    filter_upwards [packetRestriction_eventually_mem_regime cut W
      (PacketRequest.nonempty M N K c).some] with a ha
    exact value ha
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  exact track.test inside (fun y => dist (v y) (ambientJet (List.replicate p z) g c) < ε)
    fun W => Metric.tendsto_nhds.mp (every W) ε hε

#print axioms derivative_power_tracking

end Hilbert16.CleanRoom.StageHistory
