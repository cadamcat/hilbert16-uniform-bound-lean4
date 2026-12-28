import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.SuffixMapAnalytic
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.OpeningSlots
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
/-! # Exact hits from the retained input map

A computed suffix is analytic and carries all earlier input values
and scales. To test the initial retention it suffices to check its
equalities at the actual image of the final domain. For an unchanged
start the only remaining condition is the equality at the anchors.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:35–58,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

theorem Endpoint.Earlier.analytic_input (h : I.Earlier E) :
    AnalyticOnNhd ℝ (I.inputAt E h) E.field.core.realDomain := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simpa [Endpoint.inputAt] using
      (show AnalyticOnNhd ℝ id I.field.core.realDomain from analyticOnNhd_id)
  · rw [Endpoint.inputAt_before hp]
    exact E.position_analytic hp

namespace Segment

theorem index_strict (V : Segment X I E) : StrictMono V.index := by
  have clock : StrictMono V.clock := by
    rcases V.initial with ⟨_, _, eq⟩ | ⟨h, _⟩
    · rw [eq]
      exact strictMono_id
    · exact h.1.1
  exact clock.comp (Endpoint.indexAt_strictMono V.earlier)

theorem input_analytic (V : Segment X I E) :
    AnalyticOnNhd ℝ V.input E.field.core.realDomain := by
  have project : AnalyticOnNhd ℝ V.retention.project (univ : Set (Space (I.n + I.k))) := by
    rw [V.retention.project_eq]
    exact fun x _ => ContinuousLinearMap.analyticAt _ x
  exact project.comp V.earlier.analytic_input (fun _ _ => mem_univ _)

theorem hits_of_image (V : Segment X I E)
    (onImage : ∀ x ∈ E.field.core.realDomain,
      V.input x ∈ X.field.core.realDomain ∧
      (∀ i, I.field.scale (V.atStart x) (V.retention.node i) = X.field.scale (V.input x) i) ∧
      ∀ i, (I.slots (V.retention.slot i)).value (V.atStart x) = (X.slots i).value (V.input x))
    (hit : ∀ a, V.input (E.anchors.point a) = X.anchors.point (V.index a)) :
    V.Hits := by
  have slots := V.retention.d_le.trans V.earlier.d_le
  refine ⟨slots, V.input_analytic, fun x hx => (onImage x hx).1, ?_, ?_, ?_, V.index_strict, hit⟩
  · intro x hx i
    obtain ⟨_, read⟩ := V.earlier.current
    have eq := read x hx (V.oldNode i)
    simp only [oldNode, Fin.cast_cast, Fin.cast_eq_self] at eq
    exact eq.symm.trans ((onImage x hx).2.1 i)
  · intro x _ j
    obtain ⟨_, flow⟩ := Endpoint.inputAt_free V.earlier
    change V.input x (Fin.natAdd X.n j) = x (Fin.natAdd E.n (V.oldFree j))
    rw [input, Retention.project, Fin.append_right]
    simpa only [atStart, oldFree, Fin.cast_cast, Fin.cast_eq_self] using flow x (V.oldFree j)
  · intro i x hx
    exact (V.earlier.slot (V.retention.slot i) (V.outputSlot i slots) rfl x hx).trans
      ((onImage x hx).2.2 i)

theorem Plain.hits {V : Segment I I E} (plain : V.Plain)
    (hit : ∀ a, V.input (E.anchors.point a) = I.anchors.point (V.index a)) : V.Hits := by
  refine V.hits_of_image ?_ hit
  intro x hx
  rw [plain.input, plain.1]
  exact ⟨V.earlier.inside x hx, fun _ => rfl, fun _ => rfl⟩

end Segment

#print axioms Endpoint.Earlier.analytic_input
#print axioms Segment.index_strict
#print axioms Segment.input_analytic
#print axioms Segment.hits_of_image
#print axioms Segment.Plain.hits

end Hilbert16.CleanRoom
