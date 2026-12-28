import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionPhysicalRowRestriction
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The common prescribed passive row library on the lower section

The refined section retains the same inserted flag signature and
new passive ordinary block. The row functions used on the lower
numerical chart are precisely those of the physically calibrated
reference. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J K : Endpoint source}

/-- The selected flag signature is constant through an actual earlier
history position. -/
theorem Endpoint.Earlier.frame_eq (h : I.Earlier J) : I.frame = J.frame := by
  have left := I.first_frame
  rw [h.first_eq_RestrictionAncestorFields] at left
  exact left.symm.trans J.first_frame

private theorem signature_of_frame_eq {X Y : Σ m k : ℕ, FlagSignature m k} (h : X = Y) : HEq X.2.2 Y.2.2 := by
  cases h
  rfl

private theorem orderEmbedding_range_cast {a b a' b' : ℕ} {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'}
    (dom : a' = a) (cod : b' = b) (same : HEq g f) (i : Fin b') :
    i ∈ range g ↔ Fin.cast cod i ∈ range f := by
  subst a'
  subst b'
  rw [eq_of_heq same,Fin.cast_eq_self]

private theorem signature_free_range_cast {m k m' k' : ℕ} {F : FlagSignature m k} {G : FlagSignature m' k'}
    (hm : m' = m) (hk : k' = k) (same : HEq G F) (i : Fin m') :
    i ∈ range G.freeNode ↔ Fin.cast hm i ∈ range F.freeNode := by
  subst m'
  subst k'
  rw [eq_of_heq same,Fin.cast_eq_self]

namespace FloorPlan

variable (R : FloorPlan I)
  {Y : Fin (I.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (p : Retention I H.endpoint) (q : Retention J K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The actual selected section pays one fixed library of the very
same ordinary row functions as the physical numerical reference.
The functions remain valid along every regime of the lower chart. -/
theorem physical_rows_on_section (rows : Rows R.extension (fun _ _ => True))
    (added : R.addedRows (Y 0).core) (node : p.node = R.extension.oldNode)
    (t : ℕ → ℕ) (ht : StrictMono t) (h : SectionOf (H.endpoint.selectAnchors t ht) K)
    (old : J.m = I.m) (ins : p.sameInsertion q) :
    ∃ (hm : K.m = R.extension.scaleCount) (hk : K.k = R.extension.freeCount)
      (same : HEq K.F R.extension.signature) (size : K.n-J.n = R.extension.ordinaryCount-I.n)
      (f : Fin K.m → Space (K.n-J.n) → ℝ),
      (∀ i, i ∉ range q.node → i ∉ range K.F.freeNode → AnalyticAt ℝ (f i) 0) ∧
      (∀ i, i ∉ range q.node → i ∉ range K.F.freeNode → ∀ W : PacketRegimeWitness K.field.core,
        ∀ᶠ a in atTop, K.field.core.realBackgroundFunction (W.point a) i =
          f i (fun j => W.point a (Fin.castAdd K.k (Fin.castLE (Nat.sub_le K.n J.n) j)))) ∧
      ∀ i, i ∉ range q.node → i ∉ range K.F.freeNode →
        ∃ g : Space (R.extension.ordinaryCount-I.n) → ℝ, AnalyticAt ℝ g 0 ∧ HEq (f i) g ∧
          (∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
            R.extension.flag.backgroundValue (Fin.cast hm i) (Fin.append u z) = g (additions R.extension u)) := by
  classical
  have frame := h.2.2.2.1.frame_eq.symm
  change K.frame = ⟨R.extension.scaleCount,R.extension.freeCount,R.extension.signature⟩ at frame
  have hm : K.m = R.extension.scaleCount := congrArg (fun x : Σ m k : ℕ, FlagSignature m k => x.1) frame
  have hk : K.k = R.extension.freeCount := congrArg (fun x : Σ m k : ℕ, FlagSignature m k => x.2.1) frame
  have same : HEq K.F R.extension.signature := signature_of_frame_eq frame
  have size : K.n-J.n = R.extension.ordinaryCount-I.n := ins.2.2.2
  have all (i : Fin K.m) (fresh : i ∉ range q.node) (dep : i ∉ range K.F.freeNode) :=
    R.physical_row_on_section H rows added t ht h hm size i
      (fun h => fresh ((orderEmbedding_range_cast old hm (ins.1.trans (heq_of_eq node)) i).mpr h))
      (fun h => dep ((signature_free_range_cast hm hk same i).mpr h))
  let f (i : Fin K.m) : Space (K.n-J.n) → ℝ :=
    if h : i ∉ range q.node ∧ i ∉ range K.F.freeNode then (all i h.1 h.2).choose else 0
  have read (i : Fin K.m) (fresh : i ∉ range q.node) (dep : i ∉ range K.F.freeNode) :
      ∃ (g : Space (R.extension.ordinaryCount-I.n) → ℝ),
        AnalyticAt ℝ (f i) 0 ∧ AnalyticAt ℝ g 0 ∧ HEq (f i) g ∧
        (∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
          R.extension.flag.backgroundValue (Fin.cast hm i) (Fin.append u z) = g (additions R.extension u)) ∧
        ∀ W : PacketRegimeWitness K.field.core, ∀ᶠ a in atTop,
          K.field.core.realBackgroundFunction (W.point a) i =
            f i (fun j => W.point a (Fin.castAdd K.k (Fin.castLE (Nat.sub_le K.n J.n) j))) := by
    have ok : i ∉ range q.node ∧ i ∉ range K.F.freeNode := ⟨fresh,dep⟩
    simpa only [f,dite_eq_left ok] using (all i ok.1 ok.2).choose_spec
  refine ⟨hm,hk,same,size,f,?_,?_,?_⟩
  · intro i fresh dep
    obtain ⟨_,an,_,_,_,_⟩ := read i fresh dep
    exact an
  · intro i fresh dep
    obtain ⟨_,_,_,_,_,actual⟩ := read i fresh dep
    exact actual
  · intro i fresh dep
    obtain ⟨g,_,an,eq,values,_⟩ := read i fresh dep
    exact ⟨g,an,eq,values⟩

#print axioms physical_rows_on_section

end FloorPlan
end Hilbert16.CleanRoom
