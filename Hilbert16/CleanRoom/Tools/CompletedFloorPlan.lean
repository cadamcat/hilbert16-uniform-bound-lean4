import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CompletedFlagRebase
import Hilbert16.CleanRoom.Tools.ReferenceUnitBounds
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The pure monomial plan at the completed ordinary chart

The rebased flag has the same number of independent inputs when the
ordinary block is dimension preserving. Keep its old node embedding,
its added backgrounds and the strict exponent. The finite reference
unit is omitted temporarily when obtaining the power-sized room on
this completed chart. Source: `05-elimination.tex:636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X V : Endpoint source}

/-- The selected completed extension has the same inserted flag and
the same added reference inputs, on the matched clock. -/
structure CompletedPlanData (R : FloorPlan X) (Q : FloorPlan V) (v u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  scales : Q.extension.scaleCount = R.extension.scaleCount
  freeCount : Q.extension.freeCount = R.extension.freeCount
  ordinaryCount : Q.extension.ordinaryCount = R.extension.ordinaryCount
  signature : HEq Q.extension.signature R.extension.signature
  node : HEq Q.extension.oldNode R.extension.oldNode
  free : HEq Q.free R.free
  exponent : HEq Q.exponent R.exponent
  pure : Q.remainder = none
  clock : Q.extension.subsequence = v ∘ u
  ordinary : ∀ a (j : Fin Q.extension.ordinaryCount) (l : Fin R.extension.ordinaryCount),
    j.val = l.val → j.val < R.extension.ordinaryCount-X.n →
      Q.extension.flag.ordinary a j = R.extension.flag.ordinary (u a) l
  freeValues : ∀ a (j : Fin Q.extension.freeCount) (l : Fin R.extension.freeCount),
    j.val = l.val → l ∉ range R.free →
      Q.extension.flag.sequence.scale a (Q.extension.signature.freeNode j) =
        R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode l)
  rows : ∀ (i : Fin R.extension.scaleCount), i ∉ range R.extension.oldNode →
    i ∉ range R.extension.signature.freeNode →
    ∃ f : Space (R.extension.ordinaryCount-X.n) → ℝ, AnalyticAt ℝ f 0 ∧
      (∀ᶠ x in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append x z ∈ R.extension.flag.chart →
        R.extension.flag.backgroundValue i (Fin.append x z) = f (additions R.extension x)) ∧
      ∀ j : Fin Q.extension.scaleCount, j.val = i.val →
        ∀ᶠ x in 𝓝 Q.extension.flag.ordinaryLimit, ∀ z, Fin.append x z ∈ Q.extension.flag.chart →
          Q.extension.flag.backgroundValue j (Fin.append x z) =
            f (fun l : Fin (R.extension.ordinaryCount-X.n) => x ⟨l.val,by omega⟩)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The completed-reference rebase supplies a floor whose strict
exponent is the same and whose reference multiplier is one. -/
theorem completed_plan_of_rebase (R : FloorPlan X) (v : ℕ → ℕ)
    (dim : V.n = X.n) (rebase : R.CompletedRebase V v) :
    ∃ (Q : FloorPlan V) (u : ℕ → ℕ), CompletedPlanData R Q v u := by
  obtain ⟨u,W,g,size,hu,nodes,frees,signature,node,fre,clock,eligible,ordinary,freeValues,rowEq⟩ := rebase
  have card : X.n ≤ R.extension.ordinaryCount := by
    simpa using Fintype.card_le_of_injective R.extension.retainedOrdinary R.extension.retainedOrdinary.injective
  have dimW : W.ordinaryCount = R.extension.ordinaryCount := by omega
  rcases W with ⟨⟨⟨M,K,N,G,flag,sub,strict,embed,scale,dependent,background,coefficient,unused⟩,sat⟩,retOrd,retValues⟩
  change M = R.extension.scaleCount at nodes
  change K = R.extension.freeCount at frees
  change N = R.extension.ordinaryCount at dimW
  subst M
  subst K
  subst N
  change HEq G R.extension.signature at signature
  obtain rfl := eq_of_heq signature
  let W : FlagSaturation (EliminationCharts.packetOrdinaryFlag V.field.core V.anchors) :=
    ⟨⟨⟨R.extension.scaleCount,R.extension.freeCount,R.extension.ordinaryCount,R.extension.signature,
      flag,sub,strict,embed,scale,dependent,background,coefficient,unused⟩,sat⟩,retOrd,retValues⟩
  let Q : FloorPlan V := ⟨W,g,eligible.1,eligible.2.1,eligible.2.2.1,eligible.2.2.2.1,
    R.exponent,R.strict,none⟩
  exact ⟨Q,u,hu,rfl,rfl,rfl,HEq.rfl,node,fre,HEq.rfl,rfl,clock,ordinary,freeValues,rowEq⟩

#print axioms completed_plan_of_rebase

end Hilbert16.CleanRoom.FloorPlan
