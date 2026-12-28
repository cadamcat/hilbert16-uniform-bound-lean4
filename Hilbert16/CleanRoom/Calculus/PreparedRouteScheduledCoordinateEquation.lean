import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegularSlot
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared equation for an explicit transverse coordinate -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.LocalElimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ}
  {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {u : Space 1}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d+1) → RealPacketField Tag F (n+1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- The selected scalar becomes an independent ordinary input by
solving its difference with the fresh coordinate in the old final
variable. The exact limiting derivative of the equation is unchanged
in that variable. Source: `04-calculus.tex:197–241,561–605,675–687`;
`05-elimination.tex:233–245,710–729`. -/
theorem scheduled_coordinate_equation (H : ScheduledPreparedChain source free Y B)
    (formation : ScheduledPreparedFormationOn source) (slot : Fin (d+1)) (fresh : Fin n)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y slot).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (base : g (Fin.append b u) = b fresh)
    (regular : fderiv ℝ g (Fin.append b u) (Pi.single (Fin.last n) 1) ≠ 0) :
    let f : PacketFormula (d+1) (n+1) m k := .add (.base slot) (.mul (.const (-1)) (.ordinary fresh.castSucc))
    ∃ read : ScheduledPreparedState.Reading Y B (value Y f),
      (read.next.fields read.slot).Positive ∧ Stage.Regular (q := 1) read.stored (fun _ => Fin.last (d+1)) := by
  dsimp only
  let f : PacketFormula (d+1) (n+1) m k := .add (.base slot) (.mul (.const (-1)) (.ordinary fresh.castSucc))
  have valid : Stage.wellFormed Y B f := ⟨trivial, trivial, trivial⟩
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start H) f valid
  let W := Y slot
  have Wcut := H.rawReady.2.2.1 slot
  have Wlaw := H.rawReady.1.complex slot
  have Wpositive := H.solverReady.2.1 slot
  have Wbound := boundedNear_of_restriction (A := B) Wcut
    (fun _ _ => rfl : EqOn W.value W.value W.core.realDomain) Wlaw Wpositive
  have coordinate : BoundedNear B.point (Fin.append b u)
      (fun x => x (Fin.castAdd k fresh.castSucc)) :=
    bounded_ordinary (v := fun t => t fresh.castSucc) (continuous_apply fresh.castSucc).continuousAt B.point
  have scalar : BoundedNear B.point (Fin.append b u) (fun _ => -(1 : ℝ)) :=
    bounded_ordinary (v := fun _ => -(1 : ℝ)) continuousAt_const B.point
  have bounded : BoundedNear B.point (Fin.append b u) (value Y f) := Wbound.add (scalar.mul coordinate)
  have positive := read.positive_of_bound bounded
  obtain ⟨L⟩ := read.ordinary_limit positive
  obtain ⟨M⟩ := limit_of_positive W Wlaw Wpositive
  have ordinary : M.value =ᶠ[𝓝 (Fin.append b u)] g := by
    have same := (M.zero_coefficient true).symm.trans (coeff true)
    exact (Germ.coe_eq.mp (congrArg Subtype.val same)).mono fun _ eq => Complex.ofReal_injective eq
  obtain ⟨r, hr, estimates⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := B) L
    read.restriction read.value_on_result
  obtain ⟨s, hs, oldEstimates⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := B) M Wcut
    (fun _ _ => rfl : EqOn W.value W.value W.core.realDomain)
  let proj : Space (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj fresh.castSucc
  let equation := g - (proj : Space (n+1) → ℝ)
  have germ : L.value =ᶠ[𝓝 (Fin.append b u)] equation := by
    filter_upwards [ball_mem_nhds _ (lt_min hr hs), ordinary] with t near identifies
    have first : t ∈ ball (Fin.append b u) r := ball_subset_ball (min_le_left r s) near
    have second : t ∈ ball (Fin.append b u) s := ball_subset_ball (min_le_right r s) near
    let x (a : ℕ) := Fin.append t (packetFreeInput (B.point a))
    have equationLimit : Tendsto (fun a => value Y f (x a)) atTop (𝓝 (L.value t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      exact (estimates ε hε).mono fun a h => by rw [Real.dist_eq]; exact h t first
    have oldLimit : Tendsto (fun a => W.value (x a)) atTop (𝓝 (g t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      exact (oldEstimates ε hε).mono fun a h => by rw [← identifies, Real.dist_eq]; exact h t second
    apply tendsto_nhds_unique equationLimit
    exact (oldLimit.sub_const (t fresh.castSucc)).congr fun a => by
      simp only [f, W, x, value, PacketFormula.eval, Fin.append_left, neg_mul, one_mul, sub_eq_add_neg]
  have projAn : AnalyticAt ℝ (⇑proj) (Fin.append b u) := proj.analyticAt _
  have eqAn : AnalyticAt ℝ equation (Fin.append b u) := an.sub projAn
  have eqGerm : realCoefficientGerm L.value L.analytic_at = realCoefficientGerm equation eqAn := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact germ.mono fun _ eq => congrArg (fun t : ℝ => (t : ℂ)) eq
  have both (side : Bool) : ((read.stored (Fin.last (d+1))).core.tree.array side).coeff 0 =
      realCoefficientGerm equation eqAn := by
    rw [read.stored_last]
    exact (L.zero_coefficient side).trans eqGerm
  have zero : equation (Fin.append b u) = 0 := by
    change g (Fin.append b u) - (Fin.append b u) (Fin.castAdd 1 fresh) = 0
    rw [base, Fin.append_left, sub_self]
  have derivative : fderiv ℝ equation (Fin.append b u) (Pi.single (Fin.last n) 1) ≠ 0 := by
    change fderiv ℝ (g - ⇑proj) (Fin.append b u) (Pi.single (Fin.last n) 1) ≠ 0
    rw [fderiv_sub an.differentiableAt projAn.differentiableAt, proj.fderiv, sub_apply]
    have sep : fresh.castSucc ≠ Fin.last n := Fin.castSucc_ne_last fresh
    change _ - (Pi.single (Fin.last n) (1 : ℝ) : Space (n+1)) fresh.castSucc ≠ 0
    rwa [Pi.single_eq_of_ne sep, sub_zero]
  exact ⟨read, positive, Stage.regular_slot read.stored (Fin.last (d+1)) eqAn both zero derivative⟩

#print axioms scheduled_coordinate_equation

end Hilbert16.CleanRoom.Route
