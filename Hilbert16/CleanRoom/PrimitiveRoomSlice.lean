import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Passive primitive arguments and slices of a projected free room

The retained coordinates of the free input are fixed at the reference
values. A unit neighbourhood in the other coordinates stays in the
positive orthant far along the same reference sequence. On each slice
the passive primitive arguments are constant on the free fibers.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:84–98`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PrimitiveRooms

open Set Filter Hilbert16.Blueprint

variable {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {old : Fin r ↪o Fin k}

/-- The free room contains the slices of the reference sequence from some index on. -/
def slice (D : RealFlagCoordinates F n b) (old : Fin r ↪o Fin k) (radius : ℕ → ℝ)
    (V : Set (Space k)) : Prop :=
  ∀ᶠ q in atTop, ∀ s : Space k,
    dist s (fun j => D.reference q (Fin.natAdd n j)) < radius q →
    (∀ i, s (old i) = D.reference q (Fin.natAdd n (old i))) → s ∈ V

/-- The projected positive room contains its unit slices far along the reference sequence. -/
theorem unit_slice (V : Set (Space r))
    (shape : D.freeDomain = {s | (∀ l, 0 < s l) ∧ s ∘ old ∈ V}) :
    slice D old (fun _ => 1) D.freeDomain := by
  have far : ∀ᶠ q in atTop, ∀ l, 1 < D.reference q (Fin.natAdd n l) := by
    refine eventually_all.mpr fun l => ?_
    filter_upwards [(D.flag.diverges (F.freeNode l)).eventually_gt_atTop 1] with q h
    let t : Space n := fun i => D.reference q (Fin.castAdd k i)
    let s : Space k := fun j => D.reference q (Fin.natAdd n j)
    have split : Fin.append t s = D.reference q := Fin.append_castAdd_natAdd
    have read := D.free_identity t (D.reference_ordinary q) s (D.reference_free q) l
    rw [split] at read
    rw [D.reference_scale,read] at h
    exact h
  filter_upwards [far] with q h s near fixed
  have inside := D.reference_free q
  rw [shape] at inside ⊢
  refine ⟨fun l => ?_,?_⟩
  · have close := (dist_le_pi_dist _ _ l).trans_lt near
    rw [Real.dist_eq,abs_lt] at close
    exact sub_pos.mp (by linarith [h l] : s l - 0 > 0)
  · have same : s ∘ old = (fun j => D.reference q (Fin.natAdd n j)) ∘ old := funext fixed
    rw [same]
    exact inside.2

section Passive

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- The primitive arguments are constant on the retained free fibers. -/
def passive (A : PrimitiveFlagMap model D) (old : Fin r ↪o Fin k) : Prop :=
  ∀ t ∈ D.ordinaryDomain, ∀ s ∈ D.freeDomain, ∀ v ∈ D.freeDomain,
    (∀ j, s (old j) = v (old j)) → A.arguments (Fin.append t s) = A.arguments (Fin.append t v)

/-- Projection on the retained inputs is sufficient. -/
theorem passive_of_projection (A : PrimitiveFlagMap model D) (old : Fin r ↪o Fin k)
    (f : Space n → Space r → Space a)
    (eq : ∀ t ∈ D.ordinaryDomain, ∀ s ∈ D.freeDomain,
      A.arguments (Fin.append t s) = f t (s ∘ old)) : passive A old := by
  intro t ht s hs v hv same
  rw [eq t ht s hs,eq t ht v hv,show s ∘ old = v ∘ old from funext same]

end Passive

#print axioms passive_of_projection
#print axioms unit_slice

end Hilbert16.PrimitiveRooms
