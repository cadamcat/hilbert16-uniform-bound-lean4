import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
/-! # Definability of physical fiber frontiers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

def physicalFiberNear {a : ℕ} (S : Set (Space (a + 2))) : Set (Space (a + 2 + 1)) :=
  {q | ∃ u v : ℝ,
    Fin.append (fun i => q (Fin.castAdd 2 i).castSucc) ![u, v] ∈ S ∧
    0 < q (Fin.last (a + 2)) + (u - q (Fin.natAdd a (0 : Fin 2)).castSucc) ∧
    0 < q (Fin.last (a + 2)) - (u - q (Fin.natAdd a (0 : Fin 2)).castSucc) ∧
    0 < q (Fin.last (a + 2)) + (v - q (Fin.natAdd a (1 : Fin 2)).castSucc) ∧
    0 < q (Fin.last (a + 2)) - (v - q (Fin.natAdd a (1 : Fin 2)).castSucc)}

theorem globallySubanalytic_physicalFiberNear {a : ℕ} {S : Set (Space (a + 2))}
    (hS : GloballySubanalytic S) : GloballySubanalytic (physicalFiberNear S) := by
  let old : Fin (a + 2) → Fin (a + 2 + 1 + 1 + 1) :=
    fun i => i.castSucc.castSucc.castSucc
  let ri : Fin (a + 2 + 1 + 1 + 1) := (Fin.last (a + 2)).castSucc.castSucc
  let ui : Fin (a + 2 + 1 + 1 + 1) := (Fin.last (a + 2 + 1)).castSucc
  let vi : Fin (a + 2 + 1 + 1 + 1) := Fin.last (a + 2 + 1 + 1)
  let replace : Fin (a + 2) → MvPolynomial (Fin (a + 2 + 1 + 1 + 1)) ℝ :=
    Fin.append (fun i => MvPolynomial.X (old (Fin.castAdd 2 i)))
      ![MvPolynomial.X ui, MvPolynomial.X vi]
  have heval (q : Space (a + 2 + 1 + 1 + 1)) :
      (fun i => MvPolynomial.eval q (replace i)) =
        Fin.append (fun i => q (old (Fin.castAdd 2 i))) ![q ui, q vi] := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [replace]
    · fin_cases j <;> simp [replace]
  let R : MvPolynomial (Fin (a + 2 + 1 + 1 + 1)) ℝ := MvPolynomial.X ri
  let U : MvPolynomial (Fin (a + 2 + 1 + 1 + 1)) ℝ := MvPolynomial.X ui
  let V : MvPolynomial (Fin (a + 2 + 1 + 1 + 1)) ℝ := MvPolynomial.X vi
  let X : MvPolynomial (Fin (a + 2 + 1 + 1 + 1)) ℝ :=
    MvPolynomial.X (old (Fin.natAdd a (0 : Fin 2)))
  let Y : MvPolynomial (Fin (a + 2 + 1 + 1 + 1)) ℝ :=
    MvPolynomial.X (old (Fin.natAdd a (1 : Fin 2)))
  have hD := (hS.polynomialPreimage replace).inter
    ((GloballySubanalytic.polynomial (R + (U - X))).inter
      ((GloballySubanalytic.polynomial (R - (U - X))).inter
        ((GloballySubanalytic.polynomial (R + (V - Y))).inter
          (GloballySubanalytic.polynomial (R - (V - Y))))))
  simp_rw [heval] at hD
  dsimp only [R, U, V, X, Y] at hD
  simp_rw [MvPolynomial.eval_add, map_sub, MvPolynomial.eval_X] at hD
  have hproj := hD.projection.projection
  simpa only [physicalFiberNear, mem_setOf_eq, mem_inter_iff, old, ri, ui, vi,
    Fin.snoc_castSucc, Fin.snoc_last] using hproj

def physicalFiberClosure {a : ℕ} (S : Set (Space (a + 2))) : Set (Space (a + 2)) :=
  {x | ∀ r : ℝ, 0 < r → Fin.snoc x r ∈ physicalFiberNear S}

theorem globallySubanalytic_physicalFiberClosure {a : ℕ} {S : Set (Space (a + 2))}
    (hS : GloballySubanalytic S) : GloballySubanalytic (physicalFiberClosure S) := by
  classical
  have hrel := globallySubanalytic_union
    (GloballySubanalytic.polynomial (MvPolynomial.X (Fin.last (a + 2)))).compl
    (globallySubanalytic_physicalFiberNear hS)
  have hGood := hrel.compl.projection.compl
  have heq : physicalFiberClosure S =
      {x : Space (a + 2) | ∃ r : ℝ,
        Fin.snoc x r ∈
          ({q : Space (a + 2 + 1) | 0 < MvPolynomial.eval q
            (MvPolynomial.X (Fin.last (a + 2)))}ᶜ ∪ physicalFiberNear S)ᶜ}ᶜ := by
    ext x
    simp only [physicalFiberClosure, mem_setOf_eq, mem_compl_iff, mem_union,
      MvPolynomial.eval_X, Fin.snoc_last]
    constructor
    · intro hx ⟨r, hr⟩
      apply hr
      by_cases h : 0 < r
      · exact Or.inr (hx r h)
      · exact Or.inl h
    · intro hx r hr
      by_contra hn
      exact hx ⟨r, fun h => h.elim (fun h => h hr) hn⟩
  rw [heq]
  exact hGood

theorem mem_physicalFiberClosure_iff {a : ℕ} (S : Set (Space (a + 2)))
    (p : Space a) (z : Plane) :
    Fin.append p (planeCoordinates z) ∈ physicalFiberClosure S ↔
      z ∈ closure {w : Plane | Fin.append p (planeCoordinates w) ∈ S} := by
  rw [Metric.mem_closure_iff]
  simp only [physicalFiberClosure, physicalFiberNear, mem_setOf_eq, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.append_left, Fin.append_right, planeCoordinates,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h r hr
    obtain ⟨u, v, hS, hux, hxu, hvy, hyv⟩ := h r hr
    refine ⟨(u, v), hS, ?_⟩
    have hu : |u - z.1| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hv : |v - z.2| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
    simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_sub_comm] using And.intro hu hv
  · intro h r hr
    obtain ⟨w, hw, hdist⟩ := h r hr
    have hdist' : |w.1 - z.1| < r ∧ |w.2 - z.2| < r := by
      simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_sub_comm] using hdist
    obtain ⟨hu₁, hu₂⟩ := abs_lt.mp hdist'.1
    obtain ⟨hv₁, hv₂⟩ := abs_lt.mp hdist'.2
    exact ⟨w.1, w.2, hw, by linarith, by linarith, by linarith, by linarith⟩

def physicalFiberFrontier {a : ℕ} (S : Set (Space (a + 2))) : Set (Space (a + 2)) :=
  physicalFiberClosure S ∩ Sᶜ

theorem globallySubanalytic_physicalFiberFrontier {a : ℕ} {S : Set (Space (a + 2))}
    (hS : GloballySubanalytic S) : GloballySubanalytic (physicalFiberFrontier S) :=
  (globallySubanalytic_physicalFiberClosure hS).inter hS.compl

theorem mem_physicalFiberFrontier_iff {a : ℕ} (S : Set (Space (a + 2)))
    (p : Space a) (hS : IsOpen {w : Plane | Fin.append p (planeCoordinates w) ∈ S})
    (z : Plane) :
    Fin.append p (planeCoordinates z) ∈ physicalFiberFrontier S ↔
      z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ S} := by
  rw [frontier, hS.interior_eq]
  exact and_congr (mem_physicalFiberClosure_iff S p z) Iff.rfl

#print axioms globallySubanalytic_physicalFiberFrontier
#print axioms mem_physicalFiberFrontier_iff

end Hilbert16.ScalarSubdivision
