import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.ActivePrimitiveReference
import Hilbert16.CleanRoom.Tools.ExpandedNearCompletion
import Hilbert16.CleanRoom.Tools.ExpandedNearLibrary
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearReal
import Hilbert16.CleanRoom.Tools.RetestRelation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # A permitted realization on a common ordinary room and reference clock

The active floor is chosen on the common sequence of a completed
block and its projected centers. Its rebased primitive test admits
all earlier corrections on a further common thinning.
Source: `05-elimination.tex:636–673,836–845,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V : Endpoint source}

/-- The selected primitive together with its power room at the active
reference. Its earlier primitive endpoint is explicit so equality of
primitive starts transports this receipt to a longer completed block. -/
def RoomedNearPrimitive (R : FloorPlan I) (D : Endpoint source) : Prop :=
  let S := R.extension
  ∃ (U : Type) (N d : ℕ) (c : Space N)
    (Z : Fin (d+1) → RealPacketField U S.signature N c)
    (B : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z B),
    let Y := H.endpoint
    ∃ (g : Retention D Y) (s : ℕ → ℕ) (size : N-D.n = S.ordinaryCount-I.n),
      g.Primitive s ∧ g.CommonRealNear ∧ HEq g.node S.oldNode ∧ HEq g.free R.free ∧
      R.primitiveRows (Z 0).core (size ▸ Nat.sub_le N D.n) ∧
      ∃ (u t : ℕ → ℕ), StrictMono u ∧ StrictMono t ∧
        (∀ a, Y.index (t a) = I.index (S.subsequence (u a)) ∧
          (∀ j : Fin Y.n, j ∉ range g.ordinary →
            ∀ l : Fin S.ordinaryCount, j.val = l.val →
            Y.field.ordinaryInput (Y.anchors.point (t a)) j = S.flag.ordinary (u a) l) ∧
          ∀ j : Fin S.freeCount, j ∉ range g.free →
            Y.field.freeInput (Y.anchors.point (t a)) j =
              S.flag.sequence.scale (u a) (S.signature.freeNode j)) ∧
        (∀ᶠ a in atTop, ∀ x : Space S.freeCount,
          dist x (Y.field.freeInput (B.point a)) < 1 →
          (∀ j, x (H.oldFree j) = Y.field.freeInput (B.point a) (H.oldFree j)) →
          x ∈ (Z 0).core.freeDomain) ∧ R.addedRoom (Z 0).core.freeDomain u

theorem PrimitiveNearReference.roomedNear {R : FloorPlan I} (h : R.PrimitiveNearReference)
    (lim : Tendsto R.value atTop (𝓝 0)) : R.RoomedNearPrimitive I.first := by
  obtain ⟨U,N,d,c,Z,B,H,g,s,size,prim,common,node,free,rows,u,v,t,hu,hv,ht,eq,slice⟩ := h
  have room := R.addedRoom_of_primitive_slice H g prim free hu hv ht (fun a => (eq a).2.1)
    (fun a => (eq a).2.2.1) (fun a => (eq a).2.2.2.2) slice lim
  refine ⟨U,N,d,c,Z,B,H,g,s,size,prim,common,node,free,rows,u,t,hu,ht,?_,slice,room⟩
  intro a
  exact ⟨(eq a).2.2.1.trans (eq a).1.symm,(eq a).2.2.2⟩

/-- Use a floor selected on the given completed clock and the exact
primitive of its active chart. All center matches survive the further
common thinning. -/
theorem permitted_along_near {R : FloorPlan I} (B : Segment X I V)
    (centers : List (ActiveCenter source)) (v : ℕ → ℕ) (hv : StrictMono v)
    (clock : ∀ a, R.extension.subsequence a = I.indexAt V B.earlier (v a))
    (centerClock : ∀ center ∈ centers, ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ a, center.completed.index (l a) = V.index (v a))
    (primitive : R.PrimitiveNearReference) (lim : Tendsto R.value atTop (𝓝 0)) : R.Permitted B centers := by
  have receipt : R.RoomedNearPrimitive V.first := B.earlier.first_eq ▸ primitive.roomedNear lim
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,common,node,free,rows,u,t,hu,ht,eq,slice,room⟩ := receipt
  have clockEq (a : ℕ) : I.index (R.extension.subsequence (u a)) = V.index (v (u a)) := by
    rw [clock]
    exact congrFun B.earlier.index_eq.symm _
  have aligned (a : ℕ) : H.endpoint.index (t a) = V.index (v (u a)) := (eq a).1.trans (clockEq a)
  have same : Matching (E := V) (J := H.endpoint) t (v ∘ u) := by
    intro a
    refine ⟨aligned a, fun j => ?_⟩
    exact (H.original_free j (t a)).trans ((congrArg (fun q => A.point q (Fin.natAdd n j))
      (aligned a)).trans (V.history.original_free j (v (u a))).symm)
  have corrected := g.correctedInputs_of_commonRealNear prim common slice
  obtain ⟨w,hw,all⟩ := corrected_all corrected (V :: V.path.map Position.before) ht (hv.comp hu) same
  refine ⟨U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,u ∘ w,v ∘ u ∘ w,t ∘ w,
    hu.comp hw,hv.comp (hu.comp hw),ht.comp hw,?_,?_,correctedAt_of_all all,room.along hw⟩
  · intro center mem
    obtain ⟨l,hl,e⟩ := centerClock center mem
    exact ⟨l ∘ u ∘ w, hl.comp (hu.comp hw),fun a => e (u (w a))⟩
  · intro a
    exact ⟨clockEq (w a),clock (u (w a)),aligned (w a),(eq (w a)).2⟩

/-- The relative primitive library supplies every eligible plan on a
clock shared by the completed block and its centers. -/
theorem permitted_along_near_of_library {R : FloorPlan I} (B : Segment X I V)
    (centers : List (ActiveCenter source)) (v : ℕ → ℕ) (hv : StrictMono v)
    (clock : ∀ a, R.extension.subsequence a = I.indexAt V B.earlier (v a))
    (centerClock : ∀ center ∈ centers, ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ a, center.completed.index (l a) = V.index (v a))
    (library : RelativePrimitiveNearLibrary source) (rows : Rows R.extension (fun _ _ => True))
    (lim : Tendsto R.value atTop (𝓝 0)) : R.Permitted B centers :=
  permitted_along_near B centers v hv clock centerClock (primitiveNearReference_of_library R rows library) lim

/-- The outstanding relative occurrence test suffices to realize
the prescribed numerical chain on the shared selected clock. -/
theorem permitted_along_of_relative_occurrences {R : FloorPlan I} (B : Segment X I V)
    (centers : List (ActiveCenter source)) (v : ℕ → ℕ) (hv : StrictMono v)
    (clock : ∀ a, R.extension.subsequence a = I.indexAt V B.earlier (v a))
    (centerClock : ∀ center ∈ centers, ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ a, center.completed.index (l a) = V.index (v a))
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source)
    (complete : RelativePrimitiveCompletion source) (rows : Rows R.extension (fun _ _ => True))
    (lim : Tendsto R.value atTop (𝓝 0)) : R.Permitted B centers :=
  permitted_along_near_of_library B centers v hv clock centerClock
    (relativePrimitiveNearLibrary_of_expanded recorded (expandedNearLibrary_of_realFormal record recorded complete))
    rows lim

#print axioms permitted_along_of_relative_occurrences
#print axioms PrimitiveNearReference.roomedNear
#print axioms permitted_along_near
#print axioms permitted_along_near_of_library

end Hilbert16.CleanRoom.FloorPlan
