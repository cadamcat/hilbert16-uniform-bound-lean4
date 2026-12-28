import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledGrowthExponents
import Hilbert16.CleanRoom.Calculus.ScheduledNestedCuts
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SourceFinite
import Hilbert16.Retest.PrefixSupport
/-! # Announcing old factors with a solved parent label

For each signed parent prefix take all the projected factors of all
its descendants. This is finite, by the finite prefix inventories
for the values and the sheet estimates. Projecting one of the
additional factors to an earlier depth gives the factor already
announced at that depth.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:245–306,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m q : ℕ}

def OldItem.rawPrefix (p : ℕ) : OldItem m q → OldItem m q
  | .raw s ν | .transition s ν _ => .raw s (cut p ν)

theorem OldItem.rawPrefix_later {r d : ℕ} (le : r ≤ d) (x : OldItem m q) :
    (x.rawPrefix d).rawPrefix r = x.rawPrefix r := by
  cases x <;> simp only [rawPrefix, cut_of_later le]

def LabelExtension (x y : Bool × PacketLabel m) : Prop :=
  x.1 = y.1 ∧ x.2.1.val ≤ y.2.1.val ∧
    cut x.2.1.val (ofPrefix y.2.1 y.2.2) = ofPrefix x.2.1 x.2.2

theorem LabelExtension.trans {x y z : Bool × PacketLabel m}
    (xy : LabelExtension x y) (yz : LabelExtension y z) : LabelExtension x z :=
  ⟨xy.1.trans yz.1, xy.2.1.trans yz.2.1, by
    rw [← cut_of_later xy.2.1, yz.2.2, xy.2.2]⟩

def ProjectedFactors (T : Bool × PacketLabel m → Finset (OldItem m q))
    (x : Bool × PacketLabel m) : Set (OldItem m q) :=
  {z | ∃ y, LabelExtension x y ∧ ∃ o ∈ T y, z = o.rawPrefix x.2.1.val}

def FiniteFactors (T : Bool × PacketLabel m → Finset (OldItem m q)) : Prop :=
  ∀ x, (ProjectedFactors T x).Finite

variable {T : Bool × PacketLabel m → Finset (OldItem m q)}

def FiniteFactors.complete (h : FiniteFactors T) (x : Bool × PacketLabel m) : Finset (OldItem m q) :=
  T x ∪ (h x).toFinset

theorem FiniteFactors.contains (h : FiniteFactors T) (x) : T x ⊆ h.complete x :=
  Finset.subset_union_left

theorem FiniteFactors.prefix (h : FiniteFactors T) {x y : Bool × PacketLabel m}
    (xy : LabelExtension x y) {o : OldItem m q} (used : o ∈ h.complete y) :
    o.rawPrefix x.2.1.val ∈ h.complete x := by
  refine Finset.mem_union_right _ ((h x).mem_toFinset.mpr ?_)
  rcases Finset.mem_union.mp used with direct | deeper
  · exact ⟨y, xy, o, direct, rfl⟩
  · obtain ⟨z, yz, w, hw, rfl⟩ := (h y).mem_toFinset.mp deeper
    exact ⟨z, xy.trans yz, w, hw, w.rawPrefix_later xy.2.1⟩

theorem finiteFactors_of_exponents
    (project : ∀ sign (p : Fin (m + 1)) (r : ℕ), 0 < r → ∀ γ : FlagExponent m,
      ∃ U : Finset (FlagExponent m), ∀ α, cut r (ofPrefix p α) = γ →
        ∀ o ∈ T (sign, ⟨p, α⟩), ∃ s ν, o = OldItem.raw s ν ∧ cut r ν ∈ U) :
    FiniteFactors T := by
  classical
  letI := Fintype.ofFinite (Source m q)
  intro x
  let r := x.2.1.val
  let γ := ofPrefix x.2.1 x.2.2
  have one (p : Fin (m + 1)) : ∃ U : Finset (FlagExponent m), ∀ α, cut r (ofPrefix p α) = γ →
      ∀ o ∈ T (x.1, ⟨p, α⟩), ∃ s ν, o.rawPrefix r = .raw s ν ∧ ν ∈ U := by
    by_cases hr : 0 < r
    · obtain ⟨U, covers⟩ := project x.1 p r hr γ
      refine ⟨U, fun α eq o ho => ?_⟩
      obtain ⟨s, ν, rfl, mem⟩ := covers α eq o ho
      exact ⟨s, _, rfl, mem⟩
    · have zero (ν : FlagExponent m) : cut r ν = 0 := coordinates_ext fun i => by
        rw [cut_coordinates, ite_eq_right (by omega), coordinates_zero]
      refine ⟨{0}, fun α eq o ho => ?_⟩
      cases o with
      | raw s ν | transition s ν _ => exact ⟨s, 0, by rw [OldItem.rawPrefix, zero], Finset.mem_singleton_self _⟩
  choose U covers using one
  let all := (Finset.univ : Finset (Fin (m + 1))).biUnion U
  refine ((Finset.univ.biUnion fun s : Source m q => all.image (OldItem.raw s)).finite_toSet).subset ?_
  rintro _ ⟨⟨sign, p, α⟩, ext, o, active, rfl⟩
  change x.1 = sign ∧ _ at ext
  obtain ⟨rfl, _, eq⟩ := ext
  obtain ⟨s, ν, same, mem⟩ := covers p α eq o active
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨ν, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, mem⟩, same.symm⟩⟩

#print axioms FiniteFactors.prefix
#print axioms finiteFactors_of_exponents

end Hilbert16.CleanRoom.Series
