import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The transverse monomial at a corrected exogenous input

At a calibrated thickness the exogenous input is fixed by the correction.
When it determines the transverse monomial, the generator bounds at the
final hit imply a power lower bound at that very value of the input.
Source: `05-elimination.tex:69–82,233–252,389–400,419–423,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A} {X I Y J D : Endpoint origin.prepared}
  {C : Segment Y J D} {L : Layout C e r}

theorem Packages.EliminationLift.exogenous_width_bound (lift : Packages.EliminationLift origin)
    (R : LiftRequest X I L) {d l : ℕ} {c : Space l} {u : Space 1}
    {t : ThicknessFloor d l I.m I.k} (mode : R.mode = .thickness c u t)
    {powers : Powers} {order : ℕ} (moderate : R.Moderate powers order)
    (calibrated : R.Calibrated) (j : Fin e) (g : ℝ → ℝ)
    (reads : ∀ z ∈ I.field.core.realDomain,
      Real.exp (-(∑ i, t.width.exponent i * I.field.scale z i)) =
        g (z (R.ambientSlot (L.exogenous j)))) :
    ∃ (time : ℕ → ℕ) (p : ℕ), StrictMono time ∧ ∀ᶠ i in atTop,
      R.referenceTransverse (time i) ^ p ≤
        g (R.ambientHit (time i) (R.ambientSlot (L.exogenous j))) := by
  obtain ⟨threshold, build⟩ := lift order powers
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, H, out⟩ :=
    build (fun _ => D) (fun _ => C) (fun _ => L) (fun _ => R)
      (fun _ => rfl) (fun _ => rfl) (fun _ => moderate) 0 0
  obtain ⟨V, _, _, M, _, comparisons, _, _, _, _, _, conditioned⟩ := out
  have thick : R.mode.fresh = 1 := by rw [mode]; rfl
  obtain ⟨profile, prefixInv, _, correction⟩ := conditioned (Or.inl thick)
  have cal : R.CalibratedAt (threshold + 0) := by
    unfold LiftRequest.CalibratedAt
    rw [mode]
    trivial
  obtain ⟨_, time, _, _, kept, _, _, accurate⟩ := (correction calibrated).2 0 le_rfl cal
  obtain ⟨_, remaining, ht, _, _, placed, covers, _, indices⟩ := kept.2.2
  have fresh : ¬ R.consumed j := by simp [LiftRequest.consumed, mode]
  obtain ⟨j', hj⟩ := (covers j).mpr fresh
  have slot := placed j'
  rw [hj] at slot
  have charges := comparisons.1.thickness_width mode
  have pos : ∀ᶠ i in atTop, 0 ≤ R.ambientReferenceTransverse (I.indexAt H.endpoint V.earlier i) := by
    filter_upwards [accurate 1 one_pos] with i hi
    rw [indices i]
    exact hi.1.le
  obtain ⟨p, bound⟩ := prefixInv.moderate_at_hit pos _ charges
  refine ⟨time, p, ht, ?_⟩
  filter_upwards [bound, accurate 1 one_pos] with i hi ha
  have exo : V.atStart (H.endpoint.anchors.point i) (M.exogenous j') =
      R.ambientHit (time i) (M.exogenous j') := by
    rw [M.unchanged _ (H.endpoint.anchors.admissible i)]
    have value := congrFun ha.2.2.2.2.1 j'
    simpa only [unknownBlock, Layout.anchor, LiftRequest.approximate, LiftRequest.withParameter,
      Fin.append_right] using value
  rw [slot] at exo
  have room := V.earlier.inside _ (H.endpoint.anchors.admissible i)
  have eq := reads _ room
  change Real.exp (-(∑ j, t.width.exponent j * I.field.scale
    (V.atStart (H.endpoint.anchors.point i)) j)) =
      g (V.atStart (H.endpoint.anchors.point i) (R.ambientSlot (L.exogenous j))) at eq
  have low := hi.1
  rw [Function.comp_apply, indices i, R.ambientReferenceTransverse_at] at low
  rw [← exo, ← eq]
  exact low

#print axioms Packages.EliminationLift.exogenous_width_bound

end Hilbert16.CleanRoom
