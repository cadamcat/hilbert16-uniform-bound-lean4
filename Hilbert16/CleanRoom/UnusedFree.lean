import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Independence of inserted free inputs

Compare two points of the current open room differing only in
those coordinates. Translation identifies the two local functions
and hence their derivatives, without joining the two points by
a segment in the room.
Source: `04-calculus.tex:90–127,1107–1137`, `05-elimination.tex:138–155,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n k : ℕ} {kept : Set (Fin k)} {x y : Space (n + k)}

def FreePair (kept : Set (Fin k)) (x y : Space (n + k)) : Prop :=
  (∀ i : Fin n, x (Fin.castAdd k i) = y (Fin.castAdd k i)) ∧
  ∀ i ∈ kept, x (Fin.natAdd n i) = y (Fin.natAdd n i)

theorem FreePair.ordinary (h : FreePair kept x y) (i : Fin n) :
    x (Fin.castAdd k i) = y (Fin.castAdd k i) := h.1 i

theorem FreePair.free (h : FreePair kept x y) (i : Fin k) (hi : i ∈ kept) :
    x (Fin.natAdd n i) = y (Fin.natAdd n i) := h.2 i hi

theorem FreePair.of_blocks
    (ord : ∀ i : Fin n, x (Fin.castAdd k i) = y (Fin.castAdd k i))
    (fixed : ∀ i ∈ kept, x (Fin.natAdd n i) = y (Fin.natAdd n i)) :
    FreePair kept x y := ⟨ord, fixed⟩

def UnusedFree (kept : Set (Fin k)) (U : Set (Space (n + k))) (f : Space (n + k) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, FreePair kept x y → f x = f y

namespace UnusedFree

variable {U : Set (Space (n + k))} {f : Space (n + k) → ℝ}

theorem derivative (h : UnusedFree kept U f) (op : IsOpen U) (v : Space (n + k)) :
    UnusedFree kept U (fun x => fderiv ℝ f x v) := by
  intro x hx y hy pair
  let a := y - x
  have move : x + a = y := add_sub_cancel _ _
  have near : ∀ᶠ z in 𝓝 x, z + a ∈ U :=
    ((continuous_id.add continuous_const).tendsto x).eventually
      (op.mem_nhds (show x + a ∈ U by rwa [move]))
  have eq : f =ᶠ[𝓝 x] fun z => f (z + a) := by
    filter_upwards [op.mem_nhds hx, near] with z hz ha
    apply h z hz _ ha
    exact ⟨fun i => by simp [a, pair.ordinary i],
      fun i hi => by simp [a, pair.free i hi]⟩
  change fderiv ℝ f x v = fderiv ℝ f y v
  rw [eq.fderiv_eq, fderiv_comp_add_right, move]

theorem partial_zero {j : Fin k} (h : UnusedFree kept U f) (fresh : j ∉ kept) (op : IsOpen U)
    (hx : x ∈ U) (diff : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (Pi.single (Fin.natAdd n j) 1) = 0 := by
  let v : Space (n + k) := Pi.single (Fin.natAdd n j) 1
  let g := fun t : ℝ => x + t • v
  have zero : g 0 = x := by simp [g]
  have line : HasDerivAt g v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have same : f ∘ g =ᶠ[𝓝 (0 : ℝ)] fun _ => f x := by
    filter_upwards [line.continuousAt.eventually (op.mem_nhds (show g 0 ∈ U by rwa [zero]))]
      with t ht
    apply h _ ht x hx
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have ne : Fin.castAdd k i ≠ Fin.natAdd n j := by
        simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
        omega
      simp [g, v, ne]
    · have ne : i ≠ j := fun e => fresh (e ▸ hi)
      simp [g, v, ne]
  have hd : DifferentiableAt ℝ f (g 0) := by rwa [zero]
  have sol := (hd.hasFDerivAt.comp_hasDerivAt 0 line).congr_of_eventuallyEq same.symm
  rw [zero] at sol
  exact sol.unique (hasDerivAt_const _ _)

end UnusedFree

#print axioms UnusedFree.derivative
#print axioms UnusedFree.partial_zero

end Hilbert16.CleanRoom
