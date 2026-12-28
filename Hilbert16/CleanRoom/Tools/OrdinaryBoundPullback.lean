import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedDomain
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Transport of a uniform bound once the operand has been tested -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V : Endpoint source}

theorem Endpoint.bounded_of_fixed_free_suffix (V : Endpoint source)
    (g : Space (V.n+V.k) → ℝ) (K : ℝ) (hK : 0 < K)
    (bound : ∀ (Z : Endpoint source) (tail : V.Earlier Z), tail.fixedFree →
      ∀ᶠ i in atTop, |g (V.inputAt Z tail (Z.anchors.point i))| ≤ K) :
    PacketFormula.BoundedNear V.anchors.point V.b g := by
  obtain ⟨r, hr, ev⟩ := V.ordinary_of_suffix (fun y => |g y| ≤ K) bound
  refine ⟨r,K,hr,hK,?_⟩
  filter_upwards [ev] with i hi t ht
  apply hi
  · have eq : V.field.ordinaryInput (Fin.append t (V.field.freeInput (V.anchors.point i))) = t :=
      funext fun _ => Fin.append_left _ _ _
    exact eq.symm ▸ mem_ball.mp ht
  · exact funext fun _ => Fin.append_right _ _ _

/-- After a positive operand has passed the ordinary test its bound
survives all further actual substitutions, including corrections
that vary added free inputs. The bound is chosen on the earlier
field before any later variation of the references. -/
theorem Endpoint.Earlier.bounded_near_pullback (h : U.Earlier V)
    (f : U.Expression) (ok : (U.history.packet f).isSome)
    (pos : ((U.history.packet f).get ok).Positive) :
    PacketFormula.BoundedNear V.anchors.point V.b
      (U.history.value f ∘ U.inputAt V h) := by
  obtain ⟨r,K,hr,hK,bound⟩ := U.history.words_near f ok pos 0 1
  obtain ⟨t,ht,dom⟩ := room_of_restriction (U.history.packet_result _ (Option.some_get ok).symm).1 U.anchors 1
  refine V.bounded_of_fixed_free_suffix _ K hK ?_
  intro Z tail _
  let g : U.Earlier Z := h.trans tail
  let x := U.inputAt Z g ∘ Z.anchors.point
  have track := g.tracks_anchors
  have inside : ∀ᶠ i in atTop, x i ∈ U.field.core.realDomain :=
    Eventually.of_forall fun i => g.inside _ (Z.anchors.admissible i)
  have free : ∀ᶠ i in atTop, x i ∈ frozenSlice (id : Fin U.k → Fin U.k) x i :=
    Eventually.of_forall fun i => frozenSlice_anchor _ _ i
  have near : Tendsto (fun i => x i-x i) atTop (𝓝 0) := by simp
  filter_upwards [track.segment_near inside free near hr,track.segment_near inside free near ht,
    track.1.eventually dom,track.1.eventually bound] with i h₁ h₂ hi hd
  have mem := left_mem_segment ℝ (x i) (x i)
  obtain ⟨here,ord,close⟩ := h₂ (x i) mem
  have admitted := hi (x i) here ord close
  have b := hd (x i) admitted (h₁ _ mem).2.1 close [] (by simp)
  change |U.history.value f (x i)| ≤ K at b
  change |U.history.value f ((U.inputAt V h ∘ V.inputAt Z tail) (Z.anchors.point i))| ≤ K
  rw [← Endpoint.inputAt_trans h tail]
  exact b

/-- Once a real bound has been turned into a positive formula, an
exact reading on a later chart transfers the full ordinary bound. -/
theorem Endpoint.Earlier.bounded_near_of_read (h : U.Earlier V)
    (f : U.Expression) (ok : (U.history.packet f).isSome)
    (pos : ((U.history.packet f).get ok).Positive)
    (g : Space (V.n+V.k) → ℝ)
    (read : ∀ x ∈ V.field.core.realDomain,
      U.history.value f (U.inputAt V h x) = g x) :
    PacketFormula.BoundedNear V.anchors.point V.b g := by
  exact PacketFormula.BoundedNear.of_domain_eq (P := V.field) (A := V.anchors)
    (h.bounded_near_pullback f ok pos) (fun _ hx => read _ hx)

#print axioms Endpoint.bounded_of_fixed_free_suffix
#print axioms Endpoint.Earlier.bounded_near_pullback
#print axioms Endpoint.Earlier.bounded_near_of_read

end Hilbert16.CleanRoom
