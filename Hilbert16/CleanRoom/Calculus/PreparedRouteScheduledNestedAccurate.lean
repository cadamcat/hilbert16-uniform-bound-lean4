import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedField
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledClosePrefix
/-! # Recovery of both groups of earlier record values -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


namespace Terminal.Parent.Location.Trace

variable {T₀ : Terminal V} {Q : V'.Past H.endpoint} {β : Space m} {S : T₀.Parent Q β}
    {D : S.terminal.Supply} {I : S.terminal.Occurrence D} {K : T₀.Occurrence (S.lower D)}
    {R} {L : S.Location I K} {J : Records K R}
    {ρ : ℕ → ℝ} {U : R.Independent ρ} {q N t order : ℕ}
    {Y₁ : Rows V q} {X : ScheduledParameterRows E q J.ξ}
    (Z : L.Trace J) (G : U.Paired Z.prior) (A₁ : U.Realized (R.parameterSquare Y₁ X) N order t)

namespace Return

variable {Z G A₁} (W : Z.Return G A₁)


variable {a b₁ M : ℕ}

theorem parameter_read :
    ∀ᶠ j in atTop, W.past.position.input (W.result.anchors.point j) (W.records.g.position I.parameter) =
      A₁.sample (W.s j) (J.g.position K.parameter) := by
  have limit := W.result.near_self.tendsto_source strictMono_id
  filter_upwards [limit.eventually W.projected, (W.to_lower.comp limit).eventually Z.held] with j read held
  have eq := congrFun read I.parameter
  rw [W.records.g.project_eq, Z.g.project_eq] at eq
  exact eq.trans held.1

theorem active_read :
    ∀ᶠ j in atTop, W.records.projectRecords (W.past.position.input (W.result.anchors.point j)) =
      S.prior.position.input (J.projectRecords (A₁.sample (W.s j))) := by
  have limit := W.result.near_self.tendsto_source strictMono_id
  filter_upwards [limit.eventually W.projected, (W.to_lower.comp limit).eventually Z.earlier] with j read held
  exact (congrArg I.paired.project read).trans held.self_of_nhds

theorem lower_records (standard : U.reference = R.target) (scale : U.Scaled J.ρ M)
    (depth : a ≤ t) (le : a ≤ b₁) (accuracy : J.Accurate b₁) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop,
      dist (J.projectRecords (A₁.sample (W.s j))) (T₀.physical (J.terminalIndex (W.clock j))) ≤ B * W.records.ρ j ^ a ∧
      dist (W.past.position.input (W.result.anchors.point j) (W.records.g.position I.parameter))
        (D.chart.anchors.point (D.s (W.records.t j)) D.parameter) ≤ B * W.records.ρ j ^ a := by
  obtain ⟨B, hB, on⟩ := A₁.sample_error standard scale depth
  obtain ⟨C₁, hC, low⟩ := accuracy
  refine ⟨B+C₁, add_pos_of_pos_of_nonneg hB hC, ?_⟩
  filter_upwards [W.strict.tendsto_atTop.eventually on, W.grows.tendsto_atTop.eventually low,
    W.parameter_read, W.grows.tendsto_atTop.eventually (J.small.eventually (ge_mem_nhds one_pos))]
      with j gap hit read small
  have eq : W.records.ρ j = J.ρ (W.clock j) := congrFun W.cost _
  have less := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (J.positive _).le small le) hC
  rw [eq, add_mul, read]
  constructor
  · refine (dist_triangle _ (J.projectRecords (R.target (W.clock j))) _).trans (add_le_add
      ((J.active_dist _ _).trans gap) ?_)
    rw [J.active_target]
    exact hit.1.trans less
  · refine (dist_triangle _ (R.target (W.clock j) (J.g.position K.parameter)) _).trans
      (add_le_add ((dist_le_pi_dist _ _ _).trans gap) ?_)
    rw [J.inserted_target]
    exact hit.2.trans less

set_option maxHeartbeats 1300000 in
/-- The selected reference on the earlier product includes the
inserted parameter. Its accuracy is retained separately from the
exact physical hit. The remaining records obey the same bound
by the forward estimate for the older prefix.
Source: `05-elimination.tex:636–658,898–941,984–1016`. -/
theorem accurate (standard : U.reference = R.target) (scale : U.Scaled J.ρ M)
    (pos : 1 ≤ a) (depth : a ≤ t) (le : a ≤ b₁) (accuracy : J.Accurate b₁) :
    W.records.Accurate a := by
  obtain ⟨B, hB, on⟩ := W.lower_records standard scale depth le accuracy
  let f := J.terminalIndex ∘ W.clock
  have grows := J.terminal_grows.comp W.grows
  have near : T₀.mark.position.before.NearSamples (T₀.mark.position.index ∘ f) (T₀.physical ∘ f) :=
    fun ε hε => grows.tendsto_atTop.eventually (T₀.near_physical ε hε)
  have old := T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member
  obtain ⟨K₁, hK, cap⟩ := scheduled_close_prefix old (T₀.mark.position.strict.comp grows) near
    (x := fun j => J.projectRecords (A₁.sample (W.s j))) (fun j => J.active_frozen (W.clock j) _ (A₁.sample_hit _))
    W.records.positive W.records.small pos hB (on.mono fun _ h => h.1) S.prior.member
  refine ⟨max K₁ B, hK.le.trans (le_max_left _ _), ?_⟩
  filter_upwards [on, cap, W.active_read, grows.tendsto_atTop.eventually S.eventual] with j hit h read eq
  have hp := (pow_pos (W.records.positive j) a).le
  refine ⟨?_, hit.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩
  change dist (W.records.projectRecords _) (S.center (f j)) ≤ _
  rw [read, eq]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)

end Return

end Terminal.Parent.Location.Trace

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
