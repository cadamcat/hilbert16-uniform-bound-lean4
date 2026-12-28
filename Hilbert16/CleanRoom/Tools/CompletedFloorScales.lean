import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CompletedFloorPlan
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.CleanRoom.Tools.ReferenceUnitBounds
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # Exact scales on the rebased completed clock

The original and completed exact hits have the same old scales.
The added free reference values and the added ordinary row germs
are the same on the rebased flag. Triangular uniqueness then gives
the entire scale sequence on a tail, including the added dependent
scales. Source: `02-flags.tex:192–217`, `05-elimination.tex:636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X V : Endpoint source}

namespace Endpoint

/-- The selected flag reads the actual current scale at its anchor. -/
theorem flag_scale_eq_field (E : Endpoint source) (a : ℕ) (i : Fin E.m) :
    E.anchors.flag.scale a i = E.field.scale (E.anchors.point a) i := by
  rw [RealPacketField.scale_eq_real E.field _ (E.anchors.admissible a),
    E.field.core.realScale_identity _ (E.anchors.admissible a) _,E.anchors.flag_scale]
  rfl

end Endpoint

namespace Segment

/-- A plain exact ordinary block keeps every old scale at its actual hit. -/
theorem Plain.flag_scale_at_hits {B : Segment X X V} (plain : B.Plain) (hits : B.Hits)
    (a : ℕ) (i : Fin X.m) :
    V.anchors.flag.scale a (Fin.cast B.sameFlag i) = X.anchors.flag.scale (B.index a) i := by
  rw [Endpoint.flag_scale_eq_field,Endpoint.flag_scale_eq_field,← plain.oldNode,
    hits.current _ (V.anchors.admissible a),hits.exact_hit]

end Segment

namespace FloorPlan

private theorem scales_from_free_and_background {M K : ℕ} (G : FlagSignature M K)
    (S R : FlagSequence G) (a c : ℕ)
    (free : ∀ i, i ∈ range G.freeNode → S.scale a i = R.scale c i)
    (background : ∀ i, i ∉ range G.freeNode → S.background a i = R.background c i) :
    S.scale a = R.scale c := by
  classical
  by_contra unequal
  let differing := Finset.univ.filter fun i => S.scale a i ≠ R.scale c i
  have nonempty : differing.Nonempty := by
    by_contra empty
    apply unequal
    funext j
    by_contra ne
    exact empty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
  let i := differing.max' nonempty
  have different := (Finset.mem_filter.mp (differing.max'_mem nonempty)).2
  have dependent : i ∉ range G.freeNode := fun hi => different (free i hi)
  have sums : (∑ j, G.coefficient i j * S.scale a j) = ∑ j, G.coefficient i j * R.scale c j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · have eq : S.scale a j = R.scale c j := by
        by_contra ne
        exact (not_le_of_gt h) (Finset.le_max' differing j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
      rw [eq]
    · rw [G.triangular i j (not_lt.mp h)]
      simp
  have logs : Real.log (S.scale a i) = Real.log (R.scale c i) := by
    rw [S.exact_dependency a i dependent,R.exact_dependency c i dependent,sums,background i dependent]
  exact different (Real.log_injOn_pos (S.positive a i) (R.positive c i) logs)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pure monomial of the completed flag reads the same strict
scale monomial as the chosen numerical extension on its common tail. -/
theorem CompletedPlanData.scale_and_pure_values {R : FloorPlan X} {Q : FloorPlan V} {v u : ℕ → ℕ}
    (data : CompletedPlanData R Q v u) (B : Segment X X V) (plain : B.Plain) (hits : B.Hits)
    (dim : V.n = X.n) (matched : ∀ a, R.extension.subsequence a = X.indexAt V B.earlier (v a)) :
    ∀ᶠ a in atTop, HEq (Q.extension.flag.sequence.scale a) (R.extension.flag.sequence.scale (u a)) ∧ Q.value a = R.pureValue (u a) := by
  have same : X.frame = V.frame := by rw [← X.first_frame,← V.first_frame,B.earlier.same_first]
  rcases X with ⟨TagX,mX,kX,nX,dX,FX,bX,YX,BX,HX⟩
  rcases V with ⟨TagV,mV,kV,nV,dV,FV,bV,YV,BV,HV⟩
  change (⟨mX,kX,FX⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨mV,kV,FV⟩ at same
  have hm := congrArg (fun e : Σ (m : ℕ) (k : ℕ), FlagSignature m k => e.1) same
  have hk := congrArg (fun e : Σ (m : ℕ) (k : ℕ), FlagSignature m k => e.2.1) same
  have hF : HEq FX FV := by cases same; rfl
  change mX = mV at hm
  change kX = kV at hk
  change nV = nX at dim
  subst mV
  subst kV
  subst nV
  obtain rfl := eq_of_heq hF
  let X := HX.endpoint
  let V := HV.endpoint
  change Segment X X V at B
  change FloorPlan X at R
  change FloorPlan V at Q
  obtain ⟨uStrict,scaleCount,freeCount,ordinaryCount,signature,node,free,exponent,pure,clock,ordinary,freeValues,rowEq⟩ := data
  rcases Q with ⟨⟨⟨⟨M,K,N,G,flag,sub,strict,embed,scale,dependent,background,coefficient,unused⟩,sat⟩,retOrd,retValues⟩,
    freeW,preserveW,ordinaryW,retainW,centerW,exponentW,strictW,remainderW⟩
  change M = R.extension.scaleCount at scaleCount
  change K = R.extension.freeCount at freeCount
  change N = R.extension.ordinaryCount at ordinaryCount
  subst M
  subst K
  subst N
  change HEq G R.extension.signature at signature
  obtain rfl := eq_of_heq signature
  change HEq embed R.extension.oldNode at node
  change HEq freeW R.free at free
  change HEq exponentW R.exponent at exponent
  obtain rfl := eq_of_heq node
  obtain rfl := eq_of_heq free
  obtain rfl := eq_of_heq exponent
  change remainderW = none at pure
  subst remainderW
  have oldClock (a : ℕ) : B.index (v (u a)) = R.extension.subsequence (u a) :=
    (congrFun plain.index _).trans (matched (u a)).symm
  have physical (a : ℕ) : V.anchors.flag.scale (v (u a)) = X.anchors.flag.scale (R.extension.subsequence (u a)) := by
    funext j
    have read := plain.flag_scale_at_hits hits (v (u a)) j
    change V.anchors.flag.scale (v (u a)) (Fin.cast B.sameFlag j) = X.anchors.flag.scale (B.index (v (u a))) j at read
    rw [Fin.cast_eq_self,oldClock] at read
    exact read
  have oldScale (a : ℕ) (i : Fin mX) : flag.sequence.scale a (R.extension.oldNode i) =
      R.extension.flag.sequence.scale (u a) (R.extension.oldNode i) := by
    have first := scale a i
    have second := R.extension.old_scale (u a) i
    change sub = v ∘ u at clock
    rw [clock,Function.comp_apply] at first
    exact first.trans ((congrFun (physical a) i).trans second.symm)
  have oldBackground (a : ℕ) (i : Fin mX) (dep : i ∉ range FX.freeNode) :
      flag.sequence.background a (R.extension.oldNode i) = R.extension.flag.sequence.background (u a) (R.extension.oldNode i) := by
    have first := background a i dep
    have second := R.extension.old_background (u a) i dep
    change sub = v ∘ u at clock
    rw [clock,Function.comp_apply] at first
    have eq1 := V.anchors.flag.exact_dependency (v (u a)) i dep
    have eq2 := X.anchors.flag.exact_dependency (R.extension.subsequence (u a)) i dep
    rw [physical a] at eq1
    change Real.log (X.anchors.flag.scale (R.extension.subsequence (u a)) i) =
      (∑ j, FX.coefficient i j * X.anchors.flag.scale (R.extension.subsequence (u a)) j) +
        V.anchors.flag.background (v (u a)) i at eq1
    change Real.log (X.anchors.flag.scale (R.extension.subsequence (u a)) i) =
      (∑ j, FX.coefficient i j * X.anchors.flag.scale (R.extension.subsequence (u a)) j) +
        X.anchors.flag.background (R.extension.subsequence (u a)) i at eq2
    have equal : V.anchors.flag.background (v (u a)) i = X.anchors.flag.background (R.extension.subsequence (u a)) i := by linarith
    exact first.trans (equal.trans second.symm)
  have newBackground : ∀ᶠ a in atTop, ∀ i, i ∉ range R.extension.oldNode →
      i ∉ range R.extension.signature.freeNode →
      flag.sequence.background a i = R.extension.flag.sequence.background (u a) i := by
    apply eventually_all.mpr
    intro i
    by_cases old : i ∈ range R.extension.oldNode
    · exact Eventually.of_forall fun _ h _ => (h old).elim
    by_cases dep : i ∈ range R.extension.signature.freeNode
    · exact Eventually.of_forall fun _ _ h => (h dep).elim
    obtain ⟨f,an,left,right⟩ := rowEq i old dep
    have readR := uStrict.tendsto_atTop.eventually (R.extension.flag.ordinary_converges.eventually left)
    have readQ := flag.ordinary_converges.eventually (right i rfl)
    filter_upwards [readR,readQ] with a rRead qRead _ _
    have valR := (R.extension.flag.background_identity (u a) i dep).trans (rRead _ (R.extension.flag.selected_inside (u a)))
    have valQ := (flag.background_identity a i dep).trans (qRead _ (flag.selected_inside a))
    rw [valQ,valR]
    congr 1
    funext j
    rw [additions_apply]
    let l : Fin R.extension.ordinaryCount := Fin.castLE (Nat.sub_le _ _) j
    exact ordinary a l l rfl j.isLt
  filter_upwards [newBackground] with a backgroundNew
  have freeEq (i : Fin R.extension.scaleCount) (hi : i ∈ range R.extension.signature.freeNode) :
      flag.sequence.scale a i = R.extension.flag.sequence.scale (u a) i := by
    obtain ⟨j,rfl⟩ := hi
    by_cases mem : j ∈ range R.free
    · obtain ⟨i,rfl⟩ := mem
      rw [← R.preserves]
      exact oldScale a (FX.freeNode i)
    · exact freeValues a j j rfl mem
  have bgEq (i : Fin R.extension.scaleCount) (dep : i ∉ range R.extension.signature.freeNode) :
      flag.sequence.background a i = R.extension.flag.sequence.background (u a) i := by
    by_cases old : i ∈ range R.extension.oldNode
    · obtain ⟨j,rfl⟩ := old
      have oldDep : j ∉ range FX.freeNode := by
        rintro ⟨l,rfl⟩
        exact dep ⟨R.free l,(R.preserves l).symm⟩
      exact oldBackground a j oldDep
    · exact backgroundNew i old dep
  have equal := scales_from_free_and_background R.extension.signature flag.sequence
    R.extension.flag.sequence a (u a) freeEq bgEq
  refine ⟨heq_of_eq equal,?_⟩
  change 1 * Real.exp (-(∑ i, R.exponent i * flag.sequence.scale a i)) = R.pureValue (u a)
  rw [one_mul,equal]
  rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected pure monomial reads the completed reference scales. -/
theorem CompletedPlanData.pure_values {R : FloorPlan X} {Q : FloorPlan V} {v u : ℕ → ℕ}
    (data : CompletedPlanData R Q v u) (B : Segment X X V) (plain : B.Plain) (hits : B.Hits)
    (dim : V.n = X.n) (matched : ∀ a, R.extension.subsequence a = X.indexAt V B.earlier (v a)) :
    ∀ᶠ a in atTop, Q.value a = R.pureValue (u a) :=
  (data.scale_and_pure_values B plain hits dim matched).mono fun _ h => h.2

#print axioms CompletedPlanData.scale_and_pure_values
#print axioms Segment.Plain.flag_scale_at_hits
#print axioms CompletedPlanData.pure_values

end FloorPlan
end Hilbert16.CleanRoom
