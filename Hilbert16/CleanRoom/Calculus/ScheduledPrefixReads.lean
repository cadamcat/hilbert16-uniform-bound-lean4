import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixBudget
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRaw
import Hilbert16.Retest.PrefixSupport
/-! # The old labels of a re-expanded scalar along a fixed prefix

The coefficient chosen at the zero prefix and the finite Jacobian
read are fixed. Every other old exponent is taken from the simultaneous
finite selection for the raw recursion.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
  (clean sign : Bool) (p : Fin (m + 1))

def FiniteReadPrefixes (p : Fin (m + 1))
    (K : Space p.val → Finset (Source m q × Space p.val)) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ γ : FlagExponent m, ∃ F : Finset (FlagExponent m),
    ∀ α, cut r (ofPrefix p α) = γ → ∀ x ∈ K α, cut r (ofPrefix p x.2) ∈ F

theorem series_reads_withPrefixes :
    ∃ K : Space p.val → Finset (Source m q × Space p.val),
      FiniteReadPrefixes p K ∧ ∀ α, ↑(K α) ⊆ oldLabels symbols A clean sign p ∧
        Reads (regularPoints symbols A sign p) (K α) (seriesValue symbols A clean sign p α) := by
  classical
  obtain ⟨K₀, old₀, base⟩ := regular_open symbols A sign p clean
  obtain ⟨J, oldJ, jac⟩ := jacobian_reads symbols A sign p clean
  let allowed (i : PrefixBudget m) := oldLabels symbols A clean sign p ∩
    {x | x ∈ K₀ ∪ J ∨ i.Admits (ofPrefix p x.2)}
  have fixed (i : PrefixBudget m) : ↑(K₀ ∪ J) ⊆ allowed i := by
    intro x h
    exact ⟨(Finset.coe_union K₀ J).trans_subset (union_subset old₀ oldJ) h, Or.inl h⟩
  have opened (i : PrefixBudget m) :
      ∃ L : Finset (Source m q × Space p.val), ↑L ⊆ allowed i ∧
        ∀ ρ, IsOpen (rawDomain L ρ ∩ regularPoints symbols A sign p ρ) :=
    ⟨K₀, fun x hx => fixed i (Finset.mem_union_left _ hx), base⟩
  let D := fun i => readsRing (allowed i) (regularPoints symbols A sign p) (opened i)
  obtain ⟨items, paid⟩ := PrefixBudget.reexpand symbols A clean sign p D
    (fun c i => reads_const _ c)
    (fun r i _ h => by
      obtain ⟨K, old, read⟩ := h
      exact ⟨K, old, read.wirt (Fin.natAdd n r)⟩)
    (fun i => ⟨K₀ ∪ J, fixed i, (jac.restrict base).inv fun _ _ h => h⟩)
    (fun s present ν hν i admit => by
      have use : (s, prefixOf p ν) ∈ allowed i := by
        refine ⟨mem_oldLabels symbols A present hν, Or.inr ?_⟩
        rw [ofPrefix_prefixOf, hν.1.1]
        exact admit
      refine ⟨K₀ ∪ {(s, prefixOf p ν)}, ?_, (reads_value s (prefixOf p ν)).restrict base⟩
      intro x hx
      rcases Finset.mem_union.mp hx with prev | new
      · exact fixed i (Finset.mem_union_left _ prev)
      · exact (Finset.mem_singleton.mp new).symm ▸ use)
  have read (α : Space p.val) :
      ∃ K : Finset (Source m q × Space p.val), ↑K ⊆ allowed (fun r => items r (cut r (ofPrefix p α))) ∧
        Reads (regularPoints symbols A sign p) K (seriesValue symbols A clean sign p α) := paid α
  choose K sub serves using read
  refine ⟨K, ?_, fun α => ⟨(sub α).trans inter_subset_left, serves α⟩⟩
  intro r positive γ
  refine ⟨((K₀ ∪ J).image fun x => cut r (ofPrefix p x.2)) ∪ items r γ, ?_⟩
  intro α eq x hx
  rcases (sub α hx).2 with already | extra
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ already)
  · subst γ
    exact Finset.mem_union_right _ (extra r positive)

#print axioms series_reads_withPrefixes

end Hilbert16.CleanRoom.Series
