import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.TransportWidth
import Hilbert16.Retest.PrefixSupport
/-! # The opening comparison at the placed reference hit

The selected lower inputs determine the reference width exactly.
The transverse equation and the fixed point estimate bound the
transverse coordinate by the prescribed power of that width.
Source: `05-elimination.tex:51–58,233–245,264–281,389–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

theorem slots_of_opening (calculus : Packages.FormulaPacketClosure source)
    (h : I.Earlier W) {extra : ℕ} (p : CommonInputs J W extra) (proj : CommonInputs J I 1)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : ∀ x, proj.project (I.inputAt W h x) = p.project x)
    {time : ℕ → ℕ} (ht : Tendsto time atTop atTop)
    (clock : ∀ i, I.indexAt W h i = R.referenceIndex (time i))
    (aligned : ∀ i, p.project (W.anchors.point i) = R.hit (time i))
    {w : Fin I.n} (hw : w.val = J.n) {u : ℝ} {param : ℕ → ℝ}
    (limit : Tendsto param atTop (𝓝 u))
    (fixed : ∀ᶠ i in atTop, I.inputAt W h (W.anchors.point i) (Fin.castAdd I.k w) =
      R.width.current I (I.inputAt W h (W.anchors.point i)) ^ R.mode.power * param i)
    (hm : I.m = J.m) {cnt : ℕ} {γ : Fin cnt → Space I.m}
    (nonneg : ∀ t, 0 ≤ exponentOfCoordinates I.m (γ t))
    {depth : ℕ} (stored : h.ReverseList w depth γ)
    {pw : ℕ} (hpower : 1 ≤ pw) {k' : ℕ} (free : Fin k' → Fin W.k)
    (room : RoomIn W.anchors.point (R.ambientReferenceTransverse ∘ I.indexAt W h) pw
      (frozenSlice free W.anchors.point) W.field.core.realDomain)
    (sectionRoom : RoomIn W.anchors.point (R.ambientReferenceTransverse ∘ I.indexAt W h) pw
      (frozenSlice free W.anchors.point) (p.project ⁻¹' J.field.core.realDomain))
    (budget : ℕ) (large : 2 * budget + 2 ≤ depth) :
    SlotsTrack J.slots J.anchors W.slots W.anchors p.ordinary (Fin.cast p.free.symm) free
      (R.ambientReferenceTransverse ∘ I.indexAt W h) (J.indexAt D C.earlier ∘ time) pw budget
      (fun t j => γ t (Fin.cast hm.symm j)) := by
  have bound := R.transverse_at_hit calculus h p proj lower inputs aligned hw R.power_pos limit fixed
  have scale := R.selected_scale h clock
  obtain ⟨unit, lim⟩ := R.reference_scale calculus
  rw [scale] at room sectionRoom ⊢
  refine slotsTrack_of_reverse_list calculus R.augmented h p proj lower inputs C.earlier ht aligned
    hm nonneg hw stored hpower (lim.comp ht) (ht.eventually unit) free room sectionRoom budget 1 le_rfl
    (by omega) (by omega) ⟨2 * (|u| + 1), ?_⟩
  filter_upwards [bound, ht.eventually (R.selected_width_limits calculus).1,
    limit.abs.eventually (gt_mem_nhds (lt_add_one |u|))] with i hi hp hu
  rw [pow_one, Function.comp_apply, referenceTransverse]
  rw [abs_of_pos hp] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_of_lt hu) (by norm_num)) (pow_nonneg hp.le _))

#print axioms slots_of_opening

end Hilbert16.CleanRoom.LiftRequest
