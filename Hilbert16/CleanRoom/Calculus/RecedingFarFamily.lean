import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FarFamily
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.InterleavedFlags
import Hilbert16.CleanRoom.Calculus.RecedingPaths
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.CleanRoom.Calculus.RegularFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.FlagSequences.HeightDecisions
import Hilbert16.RequestRooms.AngularRooms
/-! # Controlled families through far points after their anchors

Along a subsequence, any far points with growing levels are attained by one controlled family of tuned paths a
growing time after the anchors. The far points of a height separated subsequence lie in the even places of a regular
sequence, and its explicit paths read about columns receding before the anchors are explicit paths of another regular
sequence; their late members form the family. The paths stay in every fixed far region after their cuts, and every
common threshold is ready there, for all late members.
Source: `02-flags.tex:17–71,288–350,429–493`; `03-separation.tex:911–919,959–980`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A controlled family of tuned paths, explicit from their working starts, which passes through a subsequence of given
points a growing time after its anchors. -/
structure RecedingFarFamily (F : FlagSignature m k) (R : PacketRequest m n k b) (p : ℕ → Space k) where
  point : ℕ → ℕ
  point_mono : StrictMono point
  lead : ℕ → ℝ
  lead_large : Tendsto lead atTop atTop
  lead_nonneg : ∀ q, 0 ≤ lead q
  family : ControlledPacketTests F b R ℕ
  tuned : ∀ q, TunedFreeRules (family.test q).path
  explicit : ∀ q, ExplicitPath (family.test q).path ((family.test q).workingAnchor - R.backstep)
  anchored : ∀ q, (family.test q).workingAnchor = (family.test q).path.anchor
  hits : ∀ q, pathFreePoint (family.test q).path ((family.test q).path.anchor + lead q) = p (point q)
  ready : ∀ far, CommonFar family far → ∀ᶠ q in atTop, ∀ u, (family.test q).workingAnchor - R.backstep < u →
    far.Ready (family.test q).path u
  region : ∀ T : ℝ, 0 ≤ T → ∀ᶠ q in atTop, ∀ u, (family.test q).workingAnchor - R.backstep < u →
    pathFreePoint (family.test q).path u ∈ farFree F T

/-- Far points with growing levels lie, along a subsequence, on a controlled family of tuned paths a growing time
after their anchors. Source: `02-flags.tex:17–71,288–350,429–493`; `04-calculus.tex:46–77`. -/
theorem exists_recedingFarFamily {S : FlagSequence F} (sat : Saturated S) (hm : 0 < m) (R : PacketRequest m n k b)
    {p : ℕ → Space k} {T : ℕ → ℝ} (large : Tendsto T atTop atTop) (far : ∀ q, p q ∈ farFree F (T q)) :
    Nonempty (RecedingFarFamily F R p) := by
  obtain ⟨φ, hφ, separated₀⟩ := FlagSequences.exists_heightSeparated_subsequence (farFlags sat large far)
  have large' : Tendsto (fun q => T (φ q)) atTop atTop := large.comp hφ.tendsto_atTop
  have far' : ∀ q, p (φ q) ∈ farFree F (T (φ q)) := fun q => far (φ q)
  have separated : HeightSeparated (farFlags sat large' far') := separated₀
  obtain ⟨τ, A', limit', X, hτ, regular, -, tuned, rules, small, hits⟩ := exists_recedingPaths sat (farFlags_backgroundLimit sat large' far') separated
    (regularBlocks_farFlags sat large' far') hm (B := 2 * R.backstep) (by linarith [R.backstep_positive])
  obtain ⟨first, B, -, -, data, forward⟩ := regular.exists_familyOn R X tuned
  have tunedB (q : ℕ) : TunedFreeRules (B.test q).path := by
    obtain ⟨-, -, free, anchor, marks, real, -⟩ := data q
    exact (tuned (q + first)).of_same_free free anchor (fun l => congrFun marks _) real
  have explicitB (q : ℕ) : ExplicitPath (B.test q).path ((B.test q).workingAnchor - R.backstep) := by
    obtain ⟨working, start, free, anchor, marks, -, -⟩ := data q
    refine ExplicitPath.of_flagPaths X (q + first) free anchor marks (rules (q + first)) (small (q + first)) start ?_
    rw [working]
    linarith [R.backstep_positive]
  have readyB (H : RateThreshold m) (common : CommonFar B H) : ∀ᶠ q in atTop, ∀ u,
      (B.test q).workingAnchor - R.backstep < u → H.Ready (B.test q).path u := by
    filter_upwards [forward H common] with q ready u past
    refine ready u ?_
    rw [(data q).1] at past
    linarith [R.backstep_positive]
  refine ⟨{
    point := fun q => φ (τ (q + first))
    point_mono := hφ.comp (hτ.comp fun a b h => Nat.add_lt_add_right h first)
    lead := fun q => ((q + first : ℕ) : ℝ)
    lead_large := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat first)
    lead_nonneg := fun q => Nat.cast_nonneg _
    family := B
    tuned := tunedB
    explicit := explicitB
    anchored := fun q => (data q).1
    hits := fun q => ?_
    ready := readyB
    region := fun T₀ nonneg => ?_ }⟩
  · funext l
    have h : pathFreePoint (X.path (q + first)) ((X.path (q + first)).anchor + ((q + first : ℕ) : ℝ)) l =
        p (φ (τ (q + first))) l := by
      rw [hits (q + first)]
      exact farFlags_free sat large' far' _ l
    obtain ⟨-, -, free, anchor, -⟩ := data q
    change (Complex.exp ((B.test q).path.freeLog ((((B.test q).path.anchor + ((q + first : ℕ) : ℝ) : ℝ) : ℂ)) l)).re = _
    rw [free, anchor]
    exact h
  · obtain ⟨H, common, inside⟩ := controlledFamily_farFree sat B tunedB nonneg
    filter_upwards [readyB H common] with q hq u past
    exact inside q u past (hq u past)

#print axioms exists_recedingFarFamily

end Hilbert16.CleanRoom
