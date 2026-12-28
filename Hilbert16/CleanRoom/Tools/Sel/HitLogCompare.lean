import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogCompare
import Hilbert16.CleanRoom.HitLogContraction
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.HitModerate
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitLogLower
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftOpeningTracking
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackPrefix
/-! # Monomial comparison at each pair of chronological positions, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,283–306,319–332,345–372`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw budget cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem comparedSel.transverse_close (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedSel fr V old after p proj time R.ambientReferenceTransverse pw budget γ)
    (depth : 2 ≤ budget) {u : ℕ → ℝ} {a : ℝ} (limit : Tendsto u atTop (𝓝 a))
    (equation : ∀ᶠ i in atTop, V.atStart (E.anchors.point i) R.augmented.transverseIndex =
      R.widthPower (V.atStart (E.anchors.point i)) * u i) :
    ∀ᶠ i in atTop, V.atStart (E.anchors.point i) ∈ (R.augmented.2.2.2.1.trans C.earlier).ordinaryBall
      R.referenceTransverse (2 * (|a| + 1)) (time i) := by
  obtain ⟨fixed, near⟩ := row.zero_common
  have estimate := row.inputs (order := 0) (accuracy := 2) depth
  obtain ⟨_, _, strict, clock, keep, _, aligned, lim, units, _⟩ := row
  have pos := units.mono fun _ h => h.1
  obtain ⟨q, lower, move⟩ := estimate.lower_error_at keep aligned lim pos (by decide : 1 < 2)
  have scale : V.hitScale R.ambientReferenceTransverse = R.referenceTransverse ∘ time :=
    R.selected_scale V.earlier clock
  rw [scale] at pos move
  refine Endpoint.Earlier.ordinaryBall_of_equation _ calculus R.regular R.power_pos
    V.earlier.tracks_anchors (Eventually.of_forall fun i => V.earlier.inside _ (E.anchors.admissible i))
    fixed near limit pos R.zeroHit_width R.augmented.transverseIndex equation ?_
  filter_upwards [move 1 one_pos] with i hi
  rw [one_mul, pow_one] at hi
  exact (R.zeroHit_dist lower (time i) (V.atStart (E.anchors.point i))).trans
    (max_le_max hi.le le_rfl)

theorem comparedSel.monomial_estimates (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedSel fr V old after p proj time R.ambientReferenceTransverse pw budget γ)
    (depth : 2 ≤ budget) {u : ℕ → ℝ} {a : ℝ} (limit : Tendsto u atTop (𝓝 a))
    (equation : ∀ᶠ i in atTop, V.atStart (E.anchors.point i) R.augmented.transverseIndex =
      R.widthPower (V.atStart (E.anchors.point i)) * u i)
    (same : J.m = I.m) {ν : Space J.m} (moderate : Factors.moderate ν
      (fun t => J.field.scale (R.hit t)) R.referenceTransverse) :
    let ν' := ν ∘ Fin.cast same.symm
    Tendsto (fun i => monomialValue J.field ν (R.hit (time i)) /
      monomialValue I.field ν' (V.atStart (E.anchors.point i))) atTop (𝓝 1) ∧
    Factors.moderate ν' (fun i => I.field.scale (V.atStart (E.anchors.point i)))
      (V.hitScale R.ambientReferenceTransverse) := by
  have close := row.transverse_close calculus depth limit equation
  have h := R.augmented.2.2.2.1
  obtain ⟨_, _, strict, clock, _⟩ := row
  obtain ⟨unit, lim⟩ := R.reference_scale calculus
  have pos := unit.mono fun _ h => h.1
  have jets := calculus.2.2.2
  have hc : 0 < 2 * (|a| + 1) := by positivity
  refine ⟨h.section_ratio same C.earlier jets lim pos moderate strict.tendsto_atTop hc close, ?_⟩
  rw [Segment.hitScale, R.selected_scale V.earlier (time := time) clock]
  exact (h.trans C.earlier).moderate_near jets lim pos (h.pull_moderate same C.earlier moderate)
    strict.tendsto_atTop hc close

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.transverse_close
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.monomial_estimates
