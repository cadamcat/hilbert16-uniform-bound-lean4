import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoreCompare
/-! # Arithmetic of two readings on common independent inputs

Use the same estimates on the balls of the reference comparison
and at ordinary variations. A multiplication pays the larger of
the two growth losses. Differentiating a reading uses the actual
index retained by the projection.
Source: `05-elimination.tex:264–281,309–332,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CommonInputs

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e pw order accuracy B B₁ B₂ : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}
  {p : CommonInputs U E e} {a : ℕ → Space (E.n + E.k)} {w : ℕ → ℝ}
  {S : ℕ → Set (Space (E.n + E.k))} {f g : Space (U.n + U.k) → ℝ}
  {v z : Space (E.n + E.k) → ℝ}

def scalarEstimate (p : CommonInputs U E e) (a : ℕ → Space (E.n + E.k)) (w : ℕ → ℝ)
    (pw : ℕ) (S : ℕ → Set (Space (E.n + E.k))) (order accuracy loss : ℕ)
    (f : Space (U.n + U.k) → ℝ) (v : Space (E.n + E.k) → ℝ) : Prop :=
  NearIn a w pw S order accuracy (fun _ => v) (fun _ => f ∘ p.project) ∧
  GrowIn a w pw S order loss (fun _ => f ∘ p.project)

variable (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
include units

theorem scalarEstimate.weaken {o t L : ℕ}
    (h : p.scalarEstimate a w pw S order accuracy B f v)
    (ho : o ≤ order) (ht : t ≤ accuracy) (hl : B ≤ L) :
    p.scalarEstimate a w pw S o t L f v :=
  ⟨h.1.of_le ho ht units, h.2.of_le ho hl units⟩

theorem scalarEstimate.const (p : CommonInputs U E e) (c : ℝ) :
    p.scalarEstimate a w pw S order accuracy B (fun _ => c) (fun _ => c) :=
  ⟨NearIn.refl (fun _ _ => contDiffAt_const) (units.mono fun _ hi => hi.1.le), GrowIn.const c units⟩

theorem scalarEstimate.add
    (left : p.scalarEstimate a w pw S order accuracy B₁ f v)
    (right : p.scalarEstimate a w pw S order accuracy B₂ g z) :
    p.scalarEstimate a w pw S order accuracy (max B₁ B₂)
      (fun x => f x + g x) (fun y => v y + z y) := by
  have pos := units.mono fun _ hi => hi.1.le
  exact ⟨left.1.add right.1 pos, (left.2.of_le le_rfl (le_max_left _ _) units).add
    (right.2.of_le le_rfl (le_max_right _ _) units) pos⟩

theorem scalarEstimate.mul
    (left : p.scalarEstimate a w pw S order (accuracy + max B₁ B₂) B₁ f v)
    (right : p.scalarEstimate a w pw S order (accuracy + max B₁ B₂) B₂ g z) :
    p.scalarEstimate a w pw S order accuracy (B₁ + B₂)
      (fun x => f x * g x) (fun y => v y * z y) := by
  have weak := units.mono fun _ hi => And.intro hi.1.le hi.2
  have l := left.2.of_le le_rfl (le_max_left B₁ B₂) units
  have r := (right.1.growIn right.2 weak).of_le le_rfl (le_max_right B₁ B₂) units
  have near := left.1.mul right.1 r l (Nat.le_add_left _ _) (units.mono fun _ hi => hi.1)
  rw [Nat.add_sub_cancel] at near
  exact ⟨near, left.2.mul right.2 (units.mono fun _ hi => hi.1.le)⟩

theorem scalarEstimate.partial
    (h : p.scalarEstimate a w pw S (order + 1) accuracy B f v) (i : Fin (U.n + U.k)) :
    p.scalarEstimate a w pw S order accuracy B
      (fun x => fderiv ℝ f x (Pi.single i 1)) (fun y => fderiv ℝ v y (Pi.single (p.position i) 1)) := by
  let d : Space (E.n + E.k) := Pi.single (p.position i) 1
  have pos := units.mono fun _ hi => hi.1.le
  have eq : (fun y => fderiv ℝ (f ∘ p.project) y d) =
      (fun x => fderiv ℝ f x (Pi.single i 1)) ∘ p.project := by
    funext y
    rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from funext p.project_eq_select]
    exact fderiv_select p.ordinary.injective (Fin.cast_injective p.free.symm) f y i
  have near := h.1.deriv d pos
  have grow := h.2.deriv d pos
  rw [eq] at near grow
  exact ⟨near, grow⟩

#print axioms scalarEstimate.weaken
#print axioms scalarEstimate.const
#print axioms scalarEstimate.add
#print axioms scalarEstimate.mul
#print axioms scalarEstimate.partial

end Hilbert16.CleanRoom.CommonInputs
