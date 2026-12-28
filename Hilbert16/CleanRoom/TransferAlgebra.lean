import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Operations
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # Transporting finite calculations between retained determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {T : Type} {d : ℕ} {f g : LiftedFunction T d} {x : ComplexSpace d} {a b : T}

/-- Each representative at the first determination has one at
the second with the same germ in all independent variables.
Source: `04-calculus.tex:95–109,223–241,356–402`. -/
def Transfers (f : LiftedFunction T d) (x : ComplexSpace d) (a b : T) : Prop :=
  ∀ r : RepresentativeAt f a x, ∃ s : RepresentativeAt f b x,
    f.value r.representative =ᶠ[𝓝 x] f.value s.representative

namespace Transfers

theorem refl : Transfers f x a a :=
  fun r => ⟨r,EventuallyEq.rfl⟩

theorem constant (c : ℂ) : Transfers (liftedConstant T d c) x a b :=
  fun _ => ⟨⟨b,mem_univ _,rfl⟩,EventuallyEq.rfl⟩

theorem add (hf : Transfers f x a b) (hg : Transfers g x a b) :
    Transfers (liftedAdd f g) x a b := by
  rintro ⟨r,inside,mark⟩
  change AddRep f g at r
  obtain ⟨s,hs⟩ := hf ⟨r.repF,inside.1,r.coherentF.trans mark⟩
  obtain ⟨t,ht⟩ := hg ⟨r.repG,inside.2,r.coherentG.trans mark⟩
  let u : AddRep f g := ⟨b,s.representative,t.representative,s.same_lift,t.same_lift⟩
  refine ⟨⟨u,⟨s.contains,t.contains⟩,rfl⟩,?_⟩
  exact hs.add ht

theorem mul (hf : Transfers f x a b) (hg : Transfers g x a b) :
    Transfers (liftedMul f g) x a b := by
  rintro ⟨r,inside,mark⟩
  change AddRep f g at r
  obtain ⟨s,hs⟩ := hf ⟨r.repF,inside.1,r.coherentF.trans mark⟩
  obtain ⟨t,ht⟩ := hg ⟨r.repG,inside.2,r.coherentG.trans mark⟩
  let u : AddRep f g := ⟨b,s.representative,t.representative,s.same_lift,t.same_lift⟩
  refine ⟨⟨u,⟨s.contains,t.contains⟩,rfl⟩,?_⟩
  exact hs.mul ht

theorem exp (hf : Transfers f x a b) : Transfers (liftedExp f) x a b := by
  intro r
  obtain ⟨s,hs⟩ := hf ⟨r.representative,r.contains,r.same_lift⟩
  refine ⟨⟨s.representative,s.contains,s.same_lift⟩,?_⟩
  filter_upwards [hs] with y hy
  exact congrArg Complex.exp hy

theorem jet_germ {u v : ComplexSpace d → ℂ} (h : u =ᶠ[𝓝 x] v)
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w u =ᶠ[𝓝 x] complexIndependentJet w v := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexIndependentJet,hy]

theorem jet (hf : Transfers f x a b) (word : List (ComplexDerivativeSlot d)) :
    Transfers (liftedIndependentJet f word) x a b := by
  intro r
  obtain ⟨s,hs⟩ := hf ⟨r.representative,r.contains,r.same_lift⟩
  exact ⟨jetRepresentativeAt s word,jet_germ hs word⟩

variable {m n k : ℕ} {c : Space n}

/-- For a raw product every summand is transferred at the same
two determinations. The complete finite collision fiber is fixed
before either representative is constructed.
Source: `04-calculus.tex:245–268,280–313,387–402`. -/
theorem product (U V : RawCoefficientFamily T m n k c) (sign : Bool)
    (j : Fin (m + 1)) (ν : Space j.val) {x : ComplexSpace (n + k)}
    (left : ∀ i : RawProductIndex U V sign j ν,
      Transfers (U.raw sign ⟨j,i.val.1⟩) x a b)
    (right : ∀ i : RawProductIndex U V sign j ν,
      Transfers (V.raw sign ⟨j,i.val.2⟩) x a b) :
    Transfers (liftedRawProduct U V sign j ν) x a b := by
  rintro ⟨r,inside,mark⟩
  change RawProductRepresentative U V sign j ν at r
  have room := (r.mem_domain x).mp inside
  have l (i) := left i ⟨r.left i,(room i).1,(r.left_lift i).trans mark⟩
  have t (i) := right i ⟨r.right i,(room i).2,(r.right_lift i).trans mark⟩
  refine ⟨rawProductRepresentativeAt U V sign j ν b x
    (fun i => (l i).choose) (fun i => (t i).choose),?_⟩
  have common := Filter.eventually_all.mpr fun i => (l i).choose_spec.and (t i).choose_spec
  filter_upwards [common] with y hy
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (hy i).1 (hy i).2

#print axioms add
#print axioms mul
#print axioms jet
#print axioms product

end Transfers
end Hilbert16.CleanRoom
