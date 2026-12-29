import Batteries.Tactic.OpenPrivate
import Hilbert16.CleanRoom.GraftTerms
/-! # Terminal coefficients of the background exponential -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

open private lastLeaf LeafFnRep LeafFnRep.mk LeafFnRep.rep LeafFnRep.same_tag
  mkLeafFn lastExpRaw lastExpSeries LeafSeries.coef LeafCoef.fn LeafCoef.ord LeafCoef.atoms
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Transfer all the terminal background atoms on the finite list
at their common determination. The projection to the ordinary
coefficient domain is unchanged. Source: `04-calculus.tex:95–109,
245–268,315–354`. -/
theorem HasTerms.exponential_leaf (C : PacketCore T F n b) (p l : Fin m)
    (sign : Bool) {g : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b g)
    (atoms : List ℝ) :
    HasTerms C sign (Fin.last m) (mkLeafFn C p l sign A atoms) := by
  refine ⟨atoms.map fun a => (some l,lastLeaf p a),fun x a c _ paid => ?_⟩
  rintro ⟨r,inside,mark⟩
  have move (t : ℝ) (ht : t ∈ atoms) :=
    paid (some l,lastLeaf p t) (List.mem_map.mpr ⟨t,ht,rfl⟩)
      ⟨LeafFnRep.rep r t ht,(inside.2 t ht).1,(LeafFnRep.same_tag r t ht).trans mark⟩
  let s : LeafFnRep C p l sign atoms :=
    LeafFnRep.mk c (fun t ht => (move t ht).choose.representative)
      (fun t ht => (move t ht).choose.same_lift)
  exact ⟨⟨s,⟨inside.1,fun t ht => ⟨(move t ht).choose.contains,(inside.2 t ht).2⟩⟩,rfl⟩,
    EventuallyEq.rfl⟩

theorem AtlasTerms.last_exponential (C : PacketCore T F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (last : p.val + 1 = m) (l : Fin m) :
    AtlasTerms C (retainedLastExpTail_exists C D p hp last l).choose.atlas := by
  rw [(retainedLastExpTail_exists C D p hp last l).choose_spec.2.1]
  intro sign d α
  change HasTerms C sign d (lastExpRaw C p l sign ⟨d,α⟩)
  unfold lastExpRaw
  split
  · rename_i h
    cases h
    exact (HasTerms.band_background C sign p l).exp
  split
  · rename_i h
    have hd : d = Fin.last m := Fin.ext h.1
    subst d
    unfold LeafCoef.fn
    exact HasTerms.exponential_leaf C p l sign _ _
  · exact HasTerms.constant 0

end Hilbert16.CleanRoom.Calculation
