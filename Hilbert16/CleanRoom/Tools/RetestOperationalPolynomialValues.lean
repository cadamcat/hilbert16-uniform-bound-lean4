import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestOperationalPolynomial
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # Exact local representatives of the operational polynomial grammar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols.OperationalPolyRecipe
open Set Classical Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {σ : Type}

/-- The fixed actual local polynomial expression, using one common
determination in every sum and product. -/
def lifted {d : ℕ} (a : σ → Bool → LiftedFunction Tag d) :
    OperationalPolyRecipe σ → Bool → LiftedFunction Tag d
  | .constant c => fun _ => liftedConstant Tag d c
  | .atom v => a v
  | .add x y => fun sign => liftedAdd (lifted a x sign) (lifted a y sign)
  | .mul x y => fun sign => liftedMul (lifted a x sign) (lifted a y sign)

/-- The operational coefficient constructor retains the entire fixed
actual local polynomial expression. -/
theorem evaluate_fn (a : σ → ControlledCoefficientTail C D p) (r : OperationalPolyRecipe σ) :
    (r.evaluate a).coef.fn = r.lifted (fun v => (a v).coef.fn) := by
  induction r with
  | constant c => rfl
  | atom v => rfl
  | add x y hx hy =>
    change (fun sign => liftedAdd ((x.evaluate a).coef.fn sign) ((y.evaluate a).coef.fn sign)) = _
    rw [hx,hy]
    rfl
  | mul x y hx hy =>
    rw [evaluate,ControlledCoefficientTail.mul_fn,hx,hy]
    rfl

variable {d : ℕ}

/-- Coverage on a common lift is retained by the finite polynomial
expression, whenever every one of its atoms covers that point. -/
theorem lifted_coverage (a : σ → Bool → LiftedFunction Tag d)
    (r : OperationalPolyRecipe σ) (sign : Bool) (lift : Tag) (x : ComplexSpace d)
    (cover : ∀ v ∈ r.atoms, Nonempty (RepresentativeAt (a v sign) lift x)) :
    Nonempty (RepresentativeAt (r.lifted a sign) lift x) := by
  induction r with
  | constant c => exact ⟨⟨lift,mem_univ _,rfl⟩⟩
  | atom v => exact cover v List.mem_cons_self
  | add u v hu hv =>
    have cu : ∀ z ∈ u.atoms, Nonempty (RepresentativeAt (a z sign) lift x) :=
      fun z hz => cover z (List.mem_append_left _ hz)
    have cv : ∀ z ∈ v.atoms, Nonempty (RepresentativeAt (a z sign) lift x) :=
      fun z hz => cover z (List.mem_append_right _ hz)
    obtain ⟨U⟩ := hu cu
    obtain ⟨V⟩ := hv cv
    exact ⟨⟨⟨lift,U.representative,V.representative,U.same_lift,V.same_lift⟩,⟨U.contains,V.contains⟩,rfl⟩⟩
  | mul u v hu hv =>
    have cu : ∀ z ∈ u.atoms, Nonempty (RepresentativeAt (a z sign) lift x) :=
      fun z hz => cover z (List.mem_append_left _ hz)
    have cv : ∀ z ∈ v.atoms, Nonempty (RepresentativeAt (a z sign) lift x) :=
      fun z hz => cover z (List.mem_append_right _ hz)
    obtain ⟨U⟩ := hu cu
    obtain ⟨V⟩ := hv cv
    exact ⟨⟨⟨lift,U.representative,V.representative,U.same_lift,V.same_lift⟩,⟨U.contains,V.contains⟩,rfl⟩⟩

/-- On the original lift, the value of the actual polynomial
representative is exactly its finite formal expression in atom values. -/
theorem lifted_value (a : σ → Bool → LiftedFunction Tag d)
    (r : OperationalPolyRecipe σ) (sign : Bool) (lift : Tag) (x : ComplexSpace d)
    (v : σ → ℂ) (read : ∀ z ∈ r.atoms, ∀ h : RepresentativeAt (a z sign) lift x, h.value = v z)
    (ρ : RepresentativeAt (r.lifted a sign) lift x) : ρ.value = MvPolynomial.eval v r.polynomial := by
  induction r with
  | constant c => simp [polynomial,RepresentativeAt.value,lifted,liftedConstant]
  | atom z =>
    rw [polynomial,MvPolynomial.eval_X]
    exact read z List.mem_cons_self ρ
  | add u w hu hw =>
    let U : RepresentativeAt (u.lifted a sign) lift x :=
      ⟨ρ.representative.repF,ρ.contains.1,ρ.representative.coherentF.trans ρ.same_lift⟩
    let W : RepresentativeAt (w.lifted a sign) lift x :=
      ⟨ρ.representative.repG,ρ.contains.2,ρ.representative.coherentG.trans ρ.same_lift⟩
    change U.value + W.value = _
    rw [hu (fun z hz => read z (List.mem_append_left _ hz)) U,
      hw (fun z hz => read z (List.mem_append_right _ hz)) W,polynomial,map_add]
  | mul u w hu hw =>
    let U : RepresentativeAt (u.lifted a sign) lift x :=
      ⟨ρ.representative.repF,ρ.contains.1,ρ.representative.coherentF.trans ρ.same_lift⟩
    let W : RepresentativeAt (w.lifted a sign) lift x :=
      ⟨ρ.representative.repG,ρ.contains.2,ρ.representative.coherentG.trans ρ.same_lift⟩
    change U.value * W.value = _
    rw [hu (fun z hz => read z (List.mem_append_left _ hz)) U,
      hw (fun z hz => read z (List.mem_append_right _ hz)) W,polynomial,map_mul]

#print axioms evaluate_fn
#print axioms lifted_coverage
#print axioms lifted_value

end Hilbert16.OwningSymbols.OperationalPolyRecipe
