import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.ResidualOrigin
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The record layout after a replayed structural prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J E : Endpoint source}
  {B : Segment X X Y} {V : Segment X I J} {S : Segment Y J E}

/-- The extra input count agrees when the two starts have the same
passive insertion and the physical prefix has equal dimension. -/
theorem Segment.sameInsertion_addedCount (B : Segment X X Y) (V : Segment X I J)
    (S : Segment Y J E) (dim : Y.n=X.n) (ins : S.retention.sameInsertion V.retention) :
    V.retention.addedCount=S.retention.addedCount := by
  have one := V.retention.addedCount_size
  have two := S.retention.addedCount_size
  have dx : X.n ≤ I.n := by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective V.retention.ordinary V.retention.ordinary.injective
  have dy : Y.n ≤ J.n := by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective S.retention.ordinary S.retention.ordinary.injective
  have hk := B.sameFree
  have hK := V.sameFree
  have passive := ins.2.2.2
  omega

private theorem coordinate_eq {N : ℕ} {U : Set (Space N)} (op : IsOpen U) {a : Space N} (inside : a ∈ U)
    {i j : Fin N} (read : ∀ x ∈ U, x i=x j) : i=j := by
  have eq : (fun x : Space N => x i) =ᶠ[𝓝 a] fun x => x j :=
    (show ∀ᶠ x in 𝓝 a, x ∈ U from op.mem_nhds inside).mono read
  have derivative : fderiv ℝ (fun x : Space N => x i) a =
      fderiv ℝ (fun x : Space N => x j) a := eq.fderiv_eq
  rw [(hasFDerivAt_apply (𝕜 := ℝ) i a).fderiv,(hasFDerivAt_apply (𝕜 := ℝ) j a).fderiv] at derivative
  by_contra ne
  have test := DFunLike.congr_fun derivative (Pi.single i (1:ℝ))
  simp [ContinuousLinearMap.proj_apply,Pi.single_eq_of_ne,ne,Ne.symm ne] at test

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each lower record has its actual retained origin in the
structural replay. This constructs the composed layout and keeps
the record order and the full independent assembly, including all
added free rows. -/
theorem Layout.prepend_structural (L : Layout S 0 r)
    (Bplain : B.Plain) (Bhits : B.Hits) (dim : Y.n = X.n)
    (ins : S.retention.sameInsertion V.retention)
    (trace : ∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j))
    (clock : (V.extend S.suffix).index = B.index ∘ S.index) :
    ∃ (M : Layout (V.extend S.suffix) 0 r) (P : Space (X.n+0) →L[ℝ] Space (Y.n+0)),
      P.IsInvertible ∧ ‖P.inverse‖ ≤ 1 ∧
      (∀ a x, M.assemble a x = L.assemble a (P x)) ∧
      ∀ a x, L.assemble a (P x) ∈ E.field.core.realDomain →
        M.output a x = L.output a (P x) := by
  classical
  let A := V.extend S.suffix
  have added (i : Fin r) : L.records i ∉ range S.retention.position :=
    (L.added _).mp (Or.inl ⟨i,rfl⟩)
  choose ℓ outside path using fun i : Fin r => trace (L.records i) (added i)
  have read (x : Space (J.n+J.k)) (hx : x ∈ J.field.core.realDomain) (i : Fin r) :
      V.atStart x (ℓ i) = x (L.records i) := V.read_retained (path i) x
  have inj : Function.Injective ℓ := by
    intro i j eq
    apply L.records.injective
    refine coordinate_eq J.field.core.realDomain_open (J.anchors.admissible 0) ?_
    intro x hx
    rw [← read x hx i,← read x hx j,eq]
  let recs : Fin r ↪ Fin (I.n+I.k) := ⟨ℓ,inj⟩
  let f : Fin r → {i : Fin (I.n+I.k) // i ∉ range V.retention.position} :=
    fun i => ⟨ℓ i,outside i⟩
  have fi : Function.Injective f := fun _ _ h => inj (congrArg Subtype.val h)
  have count : V.retention.addedCount=r := by
    rw [Segment.sameInsertion_addedCount B V S dim ins,L.addedCount_eq,Nat.add_zero]
  have fs : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,by
      rw [Fintype.card_fin]
      change r = V.retention.addedCount
      exact count.symm⟩ |>.2
  have cover (i : Fin (I.n+I.k)) : i ∈ range recs ↔ i ∉ range V.retention.position := by
    constructor
    · rintro ⟨j,rfl⟩
      exact outside j
    · intro hi
      obtain ⟨j,hj⟩ := fs ⟨i,hi⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  let σ : Fin (X.n+0) ≃ Fin (Y.n+0) := finCongr (congrArg (·+0) dim.symm)
  let τ : Fin X.k ≃ Fin Y.k := finCongr B.sameFree
  let π := finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)
  have πOrd (j : Fin (X.n+0)) : π (Fin.castAdd X.k j) = Fin.castAdd Y.k (σ j) := by simp [π]
  have πFree (j : Fin X.k) : π (Fin.natAdd (X.n+0) j) = Fin.natAdd (Y.n+0) (B.oldFree j) := by
    rw [Bplain.oldFree]
    simp [π,τ]
  let P := coordinateSelector (𝕜 := ℝ) σ.symm
  let Q := coordinateSelector (𝕜 := ℝ) σ
  have right : P ∘L Q = .id ℝ (Space (Y.n+0)) := by
    apply ContinuousLinearMap.ext
    intro x
    funext j
    exact congrArg x (σ.apply_symm_apply j)
  have left : Q ∘L P = .id ℝ (Space (X.n+0)) := by
    apply ContinuousLinearMap.ext
    intro x
    funext j
    exact congrArg x (σ.symm_apply_apply j)
  have inverse : P.inverse = Q := inverse_eq right left
  have normQ : ‖Q‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro j
    exact norm_le_pi_norm x (σ j)
  have aread (i : Fin r) (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
      A.atStart x (ℓ i) = S.atStart x (L.records i) := by
    rw [Segment.extend_atStart,Function.comp_apply]
    exact read _ (S.earlier.inside _ hx) i
  have positions := Segment.replay_positions B V S Bplain ins
  let M : Layout A 0 r :=
    { perm := π.trans L.perm
      old := fun j => by rw [Equiv.trans_apply,πFree,L.old,positions.2]
      records := recs
      exogenous := ⟨Fin.elim0,fun j => Fin.elim0 j⟩
      added := by
        intro j
        constructor
        · rintro (member | ⟨x,_⟩)
          · exact (cover j).mp member
          · exact Fin.elim0 x
        · exact fun h => Or.inl ((cover j).mpr h)
      disjoint := disjoint_left.mpr fun _ _ ⟨j,_⟩ => Fin.elim0 j
      passive := fun j => Fin.elim0 j
      free_records := fun i j eq x _ => by rw [eq]; exact A.read_added_free x j
      bounded_records := fun i j eq => by
        have origin : ∃ k : Fin J.n, L.records i = Fin.castAdd J.k k := by
          induction h : L.records i using Fin.addCases with
          | left k => exact ⟨k,rfl⟩
          | right k =>
            have p := path i
            rw [show ℓ i = Fin.castAdd I.k j from eq,h,InputPlace.ofIndex_left,InputPlace.ofIndex_right] at p
            have bad := p.free_iff.mpr (rfl : InputPlace.free k.val = .free k.val)
            cases bad
        obtain ⟨k,hk⟩ := origin
        obtain ⟨g,adm,pos,val⟩ := L.bounded_records i k hk
        exact ⟨g,adm,pos,fun x hx => by
          have q := aread i x hx
          rw [show ℓ i = Fin.castAdd I.k j from eq] at q
          rw [eq]
          exact q.trans (val x hx)⟩ }
  have assembly (a : ℕ) (x : Space (X.n+0)) : M.assemble a x = L.assemble a (P x) := by
    funext j
    obtain ⟨j,rfl⟩ := M.perm.surjective j
    induction j using Fin.addCases with
    | left j =>
      have eq : M.perm (Fin.castAdd X.k j) = L.perm (Fin.castAdd Y.k (σ j)) := by
        change L.perm (π (Fin.castAdd X.k j)) = _
        rw [πOrd]
      calc
        M.assemble a x (M.perm (Fin.castAdd X.k j)) = x j := by simp [Layout.assemble]
        _ = L.assemble a (P x) (M.perm (Fin.castAdd X.k j)) := by
          rw [eq,Layout.assemble,Equiv.symm_apply_apply,Fin.append_left]
          exact congrArg x (σ.symm_apply_apply j).symm
    | right j =>
      have eq : M.perm (Fin.natAdd (X.n+0) j) = L.perm (Fin.natAdd (Y.n+0) (B.oldFree j)) := by
        change L.perm (π (Fin.natAdd (X.n+0) j)) = _
        rw [πFree]
      rw [show M.assemble a x (M.perm (Fin.natAdd (X.n+0) j)) =
        X.field.freeInput (X.anchors.point (A.index a)) j by simp [Layout.assemble]]
      rw [eq,Layout.assemble,Equiv.symm_apply_apply,Fin.append_right,clock,Function.comp_apply,
        ← Bhits.exact_hit (S.index a)]
      exact Bhits.explicit _ (Y.anchors.admissible _) j
  refine ⟨M,P,IsInvertible.of_inverse right left,inverse.symm ▸ normQ,assembly,?_⟩
  intro a x hx
  funext j
  change A.atStart (M.assemble a x) (ℓ j) = S.atStart (L.assemble a (P x)) (L.records j)
  rw [assembly]
  exact aread j _ hx

#print axioms Segment.sameInsertion_addedCount
#print axioms Layout.prepend_structural

end Hilbert16.CleanRoom
