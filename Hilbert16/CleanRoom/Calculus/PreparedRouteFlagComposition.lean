import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.FlagOperations
/-! # Successive eligible extensions of a prepared flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}
  (S : FlagSaturation O) (D : FlagSaturation S.flag)

/-- Retain the original ordinary and scale positions through two insertions.
Source: `02-flags.tex:94–130,159–188`. -/
abbrev prepared_compose_saturation : FlagSaturation O where
  toFlagRefinement := ⟨composeFlagExtension S.toFlagExtension D.toFlagExtension, D.saturated⟩
  retainedOrdinary := S.retainedOrdinary.trans D.retainedOrdinary
  retained_values a j :=
    (D.retained_values a (S.retainedOrdinary j)).trans (S.retained_values (D.subsequence a) j)

/-- The retained ordinary coordinates have their earlier limiting values.
Source: `02-flags.tex:120–130`. -/
theorem prepared_saturation_ordinary_limit :
    (fun j => D.flag.ordinaryLimit (D.retainedOrdinary j)) = S.flag.ordinaryLimit := by
  funext j
  have large := tendsto_pi_nhds.mp D.flag.ordinary_converges (D.retainedOrdinary j)
  have old := (tendsto_pi_nhds.mp S.flag.ordinary_converges j).comp D.strictMono.tendsto_atTop
  exact tendsto_nhds_unique large (old.congr fun a => (D.retained_values a j).symm)

private theorem rows_give_ordinary_backgrounds {U : FlagSaturation O}
    (headCenter : FloorPlan.additions U U.flag.ordinaryLimit = 0)
    (rows : FloorPlan.Rows U (fun _ _ => True)) : U.OrdinaryAddedBackgrounds := by
  classical
  let fresh := {i : Fin U.scaleCount // i ∉ range U.oldNode ∧ i ∉ range U.signature.freeNode}
  have models : ∀ i : fresh, ∃ f : Space (U.ordinaryCount - n) → ℝ, AnalyticAt ℝ f 0 ∧
      ∀ᶠ u in 𝓝 U.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ U.flag.chart →
        U.flag.backgroundValue i (Fin.append u z) = f (FloorPlan.additions U u) := by
    intro i
    obtain ⟨f, an, eq, _⟩ := rows i i.property.1 i.property.2
    exact ⟨f, an, eq⟩
  choose f analytic reads using models
  have limit : Tendsto (FloorPlan.additions U) (𝓝 U.flag.ordinaryLimit) (𝓝 0) := by
    rw [← headCenter]
    exact (FloorPlan.additions U).continuous.continuousAt.tendsto
  have near : ∀ᶠ u in 𝓝 U.flag.ordinaryLimit, ∀ i : fresh,
      AnalyticAt ℝ (f i) (FloorPlan.additions U u) ∧
      ∀ z, Fin.append u z ∈ U.flag.chart →
        U.flag.backgroundValue i (Fin.append u z) = f i (FloorPlan.additions U u) :=
    eventually_all.mpr fun i => (limit.eventually (analytic i).eventually_analyticAt).and (reads i)
  obtain ⟨V, admits, openV, center⟩ := eventually_nhds_iff.mp near
  refine ⟨V, openV, center, fun i freshI depI => ?_⟩
  let j : fresh := ⟨i, freshI, depI⟩
  refine ⟨f j ∘ FloorPlan.additions U, fun x hx => (admits x hx j).1.comp
    ((FloorPlan.additions U).analyticAt x), ?_⟩
  intro y hy room
  have shape : y = Fin.append (fun j => y (Fin.castAdd U.scaleCount j))
      (fun j => y (Fin.natAdd U.ordinaryCount j)) := Fin.append_castAdd_natAdd.symm
  nth_rw 1 [shape]
  exact (admits _ room j).2 _ (shape ▸ hy)

/-- Repeated promotion stays eligible at the original start. New rows
depend on the new part of the ordinary block. Earlier inserted rows
use their retained part of that block. Source:
`02-flags.tex:94–130,159–188`; `05-elimination.tex:233–239,818–852`. -/
theorem prepared_compose_eligible {u : Fin k ↪o Fin S.freeCount} {v : Fin S.freeCount ↪o Fin D.freeCount}
    (old : FloorPlan.eligible S u) (new : FloorPlan.eligible D v)
    (retained : PreparedRetainedFlagChart D) :
    FloorPlan.eligible (prepared_compose_saturation S D) (u.trans v) := by
  let U := prepared_compose_saturation S D
  let p := coordinateSelector (𝕜 := ℝ) D.retainedOrdinary
  let a := S.ordinaryCount - n
  let b := D.ordinaryCount - S.ordinaryCount
  have sizeS : n ≤ S.ordinaryCount := by
    simpa using Fintype.card_le_of_injective S.retainedOrdinary S.retainedOrdinary.injective
  have sizeD : S.ordinaryCount ≤ D.ordinaryCount := by
    simpa using Fintype.card_le_of_injective D.retainedOrdinary D.retainedOrdinary.injective
  have count : U.ordinaryCount - n = b + a := by
    change D.ordinaryCount - n = (D.ordinaryCount - S.ordinaryCount) + (S.ordinaryCount - n)
    omega
  have offset (j : Fin n) : (U.retainedOrdinary j).val = (U.ordinaryCount - n) + j.val := by
    change (D.retainedOrdinary (S.retainedOrdinary j)).val = _
    rw [new.2.2.1, old.2.2.1, count]
    exact (Nat.add_assoc b a j.val).symm
  have centered (j : Fin U.ordinaryCount) (fresh : j ∉ range U.retainedOrdinary) :
      U.flag.ordinaryLimit j = 0 := by
    by_cases keep : j ∈ range D.retainedOrdinary
    · obtain ⟨i, rfl⟩ := keep
      have h := congrFun (prepared_saturation_ordinary_limit S D) i
      exact h.trans (old.2.2.2.1 i (by
        rintro ⟨j, rfl⟩
        exact fresh ⟨j, rfl⟩))
    · exact new.2.2.2.1 j keep
  have headCenter : FloorPlan.additions U U.flag.ordinaryLimit = 0 := by
    funext j
    apply centered
    rintro ⟨i, eq⟩
    have vals := congrArg Fin.val eq
    change (U.retainedOrdinary i).val = j.val at vals
    rw [offset] at vals
    omega
  let newBlock : Space (U.ordinaryCount - n) →L[ℝ] Space b :=
    coordinateSelector (𝕜 := ℝ) (fun j => ⟨j.val, by have := j.isLt; omega⟩)
  let oldBlock : Space (U.ordinaryCount - n) →L[ℝ] Space a :=
    coordinateSelector (𝕜 := ℝ) (fun j => ⟨b + j.val, by have := j.isLt; omega⟩)
  have readNew (x : Space D.ordinaryCount) :
      FloorPlan.additions D x = newBlock (FloorPlan.additions U x) := rfl
  have readOld (x : Space D.ordinaryCount) :
      FloorPlan.additions S (p x) = oldBlock (FloorPlan.additions U x) := by
    funext j
    change x (D.retainedOrdinary (Fin.castLE (Nat.sub_le S.ordinaryCount n) j)) = _
    congr 1
    apply Fin.ext
    exact new.2.2.1 _
  have pLimit : p D.flag.ordinaryLimit = S.flag.ordinaryLimit := prepared_saturation_ordinary_limit S D
  have pTends : Tendsto p (𝓝 D.flag.ordinaryLimit) (𝓝 S.flag.ordinaryLimit) := by
    rw [← pLimit]
    exact p.continuous.continuousAt.tendsto
  have rows : FloorPlan.Rows U (fun _ _ => True) := by
    intro i fresh dep
    by_cases kept : i ∈ range D.oldNode
    · obtain ⟨j, rfl⟩ := kept
      have original : j ∉ range S.oldNode := by
        rintro ⟨l, rfl⟩
        exact fresh ⟨l, rfl⟩
      have dependent : j ∉ range S.signature.freeNode := by
        rintro ⟨l, rfl⟩
        exact dep ⟨v l, (new.1 l).symm⟩
      obtain ⟨f, an, eq, _⟩ := old.2.2.2.2 j original dependent
      have atZero : AnalyticAt ℝ f (oldBlock 0) := by simpa only [map_zero] using an
      refine ⟨f ∘ oldBlock, atZero.comp (oldBlock.analyticAt _), ?_, trivial⟩
      filter_upwards [pTends.eventually eq] with x hx z adm
      have pullback : coordinatePullback D.retainedOrdinary D.oldNode (Fin.append x z) =
          Fin.append (p x) (fun l => z (D.oldNode l)) := coordinatePullback_append _ _ _ _
      have oldRoom : Fin.append (p x) (fun l => z (D.oldNode l)) ∈ S.flag.chart :=
        pullback ▸ retained.admits _ adm
      exact (retained.background j _).trans ((congrArg (S.flag.backgroundValue j) pullback).trans
        ((hx _ oldRoom).trans (congrArg f (readOld x))))
    · obtain ⟨f, an, eq, _⟩ := new.2.2.2.2 i kept dep
      have atZero : AnalyticAt ℝ f (newBlock 0) := by simpa only [map_zero] using an
      refine ⟨f ∘ newBlock, atZero.comp (newBlock.analyticAt _), ?_, trivial⟩
      filter_upwards [eq] with x hx z adm
      exact (hx z adm).trans (congrArg f (readNew x))
  refine ⟨fun i => ?_, rows_give_ordinary_backgrounds headCenter rows, offset, centered, rows⟩
  change D.oldNode (S.oldNode (F.freeNode i)) = D.signature.freeNode (v (u i))
  rw [old.1, new.1]

#print axioms prepared_compose_saturation
#print axioms prepared_saturation_ordinary_limit
#print axioms prepared_compose_eligible

end Hilbert16.CleanRoom.Route
