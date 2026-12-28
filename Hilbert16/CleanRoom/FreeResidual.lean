import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ResidualLog
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.ResidualProduct
import Hilbert16.CleanRoom.ResidualRows
import Hilbert16.CleanRoom.StartComparison
/-! # The single free residual

Separate the independent free coordinate from the increments
of dependent scales. Its column in the triangular system acts as
the explicit source in the conversion chain. The last coefficient
of a nonempty chain has absolute value one.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–175,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d r : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
  {p : Promotion n m k} {P : RealPacketField T F (n + 1) b}
  {a : ℕ → Space ((n + 1) + k)} {node : Fin r ↪o Fin m}
  {j : Fin k}

theorem separate_coordinate (c u : Space m) (t : Fin m) :
    (∑ i, c i * u i) =
      (∑ i, c i * (u - (Pi.single t 1 : Space m)) i) + c t := by
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have at_t : (∑ i, c i * (Pi.single t 1 : Space m) i) = c t := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro i _ ne
      rw [Pi.single_eq_of_ne ne, mul_zero]
    · simp
  rw [at_t, sub_add_cancel]

theorem Target.free_direction {N : ℕ} {β : Space N} (C : PacketCore T F N β)
    {x : Space (N + k)} (hx : x ∈ C.realDomain) (j : Fin k)
    (fixed : ∀ i, i ∉ range F.freeNode →
      backgroundPartial C x (Pi.single (Fin.natAdd N j) 1) i = 0) :
    FlagDifferential F (C.realScaleFunction x) (fun i => F.coefficient i (F.freeNode j))
      (scalePartial C x (Pi.single (Fin.natAdd N j) 1) - Pi.single (F.freeNode j) 1) := by
  constructor
  · intro l
    rw [Pi.sub_apply, independent_partial C hx]
    by_cases h : l = j
    · subst l; simp
    rw [Pi.single_eq_of_ne (show Fin.natAdd N l ≠ Fin.natAdd N j by simpa using h),
      Pi.single_eq_of_ne (F.freeNode.injective.ne h), sub_zero]
  · intro i dep
    have ne : i ≠ F.freeNode j := fun e => dep ⟨j, e.symm⟩
    rw [Pi.sub_apply, Pi.single_eq_of_ne ne, sub_zero, dependent_partial C hx _ _ dep,
      fixed i dep, add_zero, separate_coordinate (F.coefficient i) _ (F.freeNode j)]

theorem soleChain.free_product
    (h : soleChain F p node a P.core.realDomain (Fin.natAdd (n + 1) j)
      (fun i y => P.core.realBackgroundFunction y i) True)
    (free : p.residual = .free j)
    (dep : ∀ i, node i ∉ range F.freeNode)
    (first : ∀ i : Fin r, i.val = 0 → |p.exponent (node i)| = 1)
    (adj : ∀ i j : Fin r, j.val = i.val + 1 → |F.coefficient (node i) (node j)| = 1)
    (unit : r = 0 → |p.exponent (F.freeNode j)| = 1)
    (exit : ∀ i : Fin r, i.val + 1 = r → |F.coefficient (node i) (F.freeNode j)| = 1)
    (base : Fin d → Space ((n + 1) + k) → ℝ)
    {x : Space ((n + 1) + k)} (hx : x ∈ P.core.realDomain)
    (fixed : ∀ i, i ∉ range F.freeNode →
      Target.backgroundPartial P.core x (Pi.single (Fin.natAdd (n + 1) j) 1) i = 0) :
    |fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) x
      (Pi.single (Fin.natAdd (n + 1) j) 1)| = ∏ i, P.scale x (node i) := by
  have eq := Target.free_direction P.core hx j fixed
  obtain ⟨initial, last⟩ := h.2.2.1 j free
  have pos (i : Fin m) : 0 < P.core.realScaleFunction x i := by
    rw [P.core.realScale_identity _ hx]
    exact Real.exp_pos _
  rw [p.log_free P base hx, abs_neg, separate_coordinate p.exponent _ (F.freeNode j),
    RealPacketField.scale_eq_real _ _ hx]
  cases r with
  | zero =>
    rw [h.empty_sum eq last, zero_add, unit rfl]
    simp
  | succ r =>
    have zero : p.exponent (F.freeNode j) = 0 := by
      by_contra active
      exact Nat.succ_ne_zero _ (initial active)
    rw [zero, add_zero, soleChain.product dep (first 0 rfl) adj h eq last pos,
      exit (Fin.last r) rfl, mul_one]

#print axioms separate_coordinate
#print axioms Target.free_direction
#print axioms soleChain.free_product

end Hilbert16.CleanRoom
