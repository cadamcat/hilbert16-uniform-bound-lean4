import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.TaylorFactorPrefixes
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Common zero prefixes of displayed source demands

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open private termFactors_displayedTerms_eq from Hilbert16.OwningSymbols.Pending.TaylorFactorPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ : Space m) {j : Fin m}
  (zero : ∀ a : Fin m, a.val < j.val → γ a = 0)
  (scale : Bool → (l : Fin m) → LaterRate l → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign l h, OrdinaryCoefficient n b (scale sign l h))
  {R : PacketRequest m n k b} (input : RequestUnderPrefix j 0 R)

include zero in
private theorem labelTerms_factor_underZero {d : Fin (m + 1)} {h : d.val ≤ m}
    {sign : Bool} {x : Space d.val} {f : Fin m × Space d.val}
    (inside : UnderPrefix j 0 ⟨d, x⟩) (member : f ∈ termFactors (labelTerms C γ sign d.val h x)) :
    UnderPrefix j 0 ⟨d, f.2⟩ := by
  obtain ⟨depth, coordinates⟩ := inside
  have onPath : x ∘ Fin.castLE depth = prefixOf γ j.val (depth.trans h) := by
    funext a
    exact (coordinates a).trans (zero _ a.isLt).symm
  have clipped := labelTerms_factor_zero_on_path C γ sign h x depth onPath member
  exact ⟨depth, congrFun clipped⟩

include zero in
private theorem displayedTerms_factor_underZero {d : Fin m} {sign : Bool} {x : Space d.val}
    {f : Fin m × Space d.val} (inside : UnderPrefix j 0 ⟨d.castSucc, x⟩)
    (member : f ∈ termFactors (displayedTerms C γ sign d x)) :
    UnderPrefix j 0 ⟨d.castSucc, f.2⟩ := by
  rw [termFactors_displayedTerms_eq] at member
  exact labelTerms_factor_underZero C γ zero inside member

include input in
private theorem displayedOutputLabel_underZero {x : Bool × PacketLabel m}
    (member : x ∈ displayedOutputLabels F C γ scale R) (depth : j.val ≤ x.2.1.val) :
    UnderPrefix j 0 x.2 := by
  classical
  rcases Finset.mem_union.mp member with inputOrZero | parents
  · rcases Finset.mem_union.mp inputOrZero with listed | zeroLabel
    · exact input.labels x listed
    · obtain ⟨u, fixed, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp zeroLabel)
      obtain ⟨sign, _, children⟩ := List.mem_flatMap.mp fixed
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp children
      exact ⟨depth, fun _ => rfl⟩
  · obtain ⟨t, transition, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp parents)
    exact input.transitions t transition

include input in
private theorem displayedSourceTransition_underZero {t : TransitionRequest m}
    (member : t ∈ displayedSourceTransitions C γ R) :
    UnderPrefix j 0 ⟨t.band.castSucc, t.prefixValues⟩ := by
  rcases List.mem_append.mp member with original | deep
  · exact input.transitions t original
  · obtain ⟨original, listed, rfl⟩ := List.mem_map.mp deep
    exact input.transitions original listed

include zero input in
private theorem displayedMainUse_underZero {u : PacketDomainUse m}
    (member : u ∈ displayedMainUses F C γ scale R) (depth : j.val ≤ u.label.1.val) :
    UnderPrefix j 0 u.label := by
  classical
  rcases List.mem_append.mp member with base | band
  · rcases List.mem_append.mp base with prefixOrBackground | zeroUse
    · rcases List.mem_append.mp prefixOrBackground with prefixUses | bg
      · rcases List.mem_append.mp prefixUses with explicit | transition
        · exact input.uses u explicit
        · obtain ⟨t, listed, selected⟩ := List.mem_flatMap.mp transition
          have parent := input.transitions t listed
          rcases List.mem_cons.mp selected with rfl | child
          · exact parent
          · obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
            exact underPrefix_child parent a
      · obtain ⟨t, listed, selected⟩ := List.mem_flatMap.mp bg
        have parent := displayedSourceTransition_underZero C γ input listed
        rcases List.mem_append.mp selected with zeroChild | factorChild
        · obtain ⟨l, _, child⟩ := List.mem_flatMap.mp zeroChild
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
          obtain ⟨before, _⟩ := parent
          exact underPrefix_child (⟨before, fun _ => rfl⟩ : UnderPrefix j 0 ⟨t.band.castSucc, 0⟩) a
        · obtain ⟨f, factor, child⟩ := List.mem_flatMap.mp factorChild
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
          exact underPrefix_child (displayedTerms_factor_underZero C γ zero parent (Finset.mem_toList.mp factor)) a
    · obtain ⟨sign, _, selected⟩ := List.mem_flatMap.mp zeroUse
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp selected
      exact ⟨depth, fun _ => rfl⟩
  · obtain ⟨x, selected, bandUse⟩ := List.mem_flatMap.mp band
    split_ifs at bandUse
    · obtain rfl := List.mem_singleton.mp bandUse
      exact input.labels x (Finset.mem_toList.mp selected)
    · exact (List.not_mem_nil bandUse).elim

include zero in
private theorem taylorFactorUse_underZero {x : Bool × PacketLabel m} {u : PacketDomainUse m}
    (member : u ∈ taylorFactorUses C γ x) (depth : j.val ≤ u.label.1.val)
    (parent : j.val ≤ x.2.1.val → UnderPrefix j 0 x.2) : UnderPrefix j 0 u.label := by
  unfold taylorFactorUses at member
  split_ifs at member
  · rcases List.mem_append.mp member with factor | zeroUse
    · obtain ⟨f, selected, rfl⟩ := List.mem_map.mp factor
      exact labelTerms_factor_underZero C γ zero (parent depth) (Finset.mem_toList.mp selected)
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp zeroUse
      exact ⟨depth, fun _ => rfl⟩
  · exact (List.not_mem_nil member).elim

include zero input in
/-- The selected common zero coordinates of the displayed output are
inherited by all generated items that reach their depth. -/
theorem displayedSourceRequest_underZeroAtOrBeyond :
    RequestUnderPrefixAtOrBeyond j 0 (displayedSourceRequest F C γ scale scaleRep R) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro l member depth
    rcases Finset.mem_union.mp member with output | nativeFactors
    · exact displayedOutputLabel_underZero C γ scale input output depth
    · obtain ⟨x, output, factor⟩ := Finset.mem_biUnion.mp nativeFactors
      unfold displayedNativeFactorLabels at factor
      split_ifs at factor with nonterminal
      · obtain ⟨f, selected, rfl⟩ := Finset.mem_image.mp factor
        let band : Fin m := ⟨x.2.1.val, nonterminal⟩
        exact displayedTerms_factor_underZero C γ zero (d := band) (x := x.2.2)
          (displayedOutputLabel_underZero C γ scale input output depth) selected
      · exact (Finset.notMem_empty _ factor).elim
  · intro u member depth
    rcases List.mem_append.mp member with direct | added
    · exact displayedMainUse_underZero C γ zero scale input direct depth
    · rcases List.mem_append.mp added with factors | terminal
      · rcases List.mem_append.mp factors with labels | uses
        · obtain ⟨x, output, read⟩ := List.mem_flatMap.mp labels
          exact taylorFactorUse_underZero C γ zero read depth
            (displayedOutputLabel_underZero C γ scale input (Finset.mem_toList.mp output))
        · obtain ⟨v, direct, read⟩ := List.mem_flatMap.mp uses
          unfold taylorFactorUsesAt at read
          split_ifs at read
          · obtain ⟨w, selected, rfl⟩ := List.mem_map.mp read
            exact taylorFactorUse_underZero C γ zero (x := (v.sign, v.label)) (u := w)
              selected depth (displayedMainUse_underZero C γ zero scale input direct)
          · exact (List.not_mem_nil read).elim
      · obtain ⟨l, _, selected⟩ := List.mem_flatMap.mp terminal
        obtain ⟨sign, _, rfl⟩ := List.mem_map.mp selected
        exact ⟨depth, fun _ => rfl⟩
  · intro t member depth
    rcases List.mem_append.mp member with original | factors
    · exact displayedSourceTransition_underZero C γ input original
    · obtain ⟨v, listed, selected⟩ := List.mem_flatMap.mp factors
      rcases List.mem_cons.mp selected with rfl | factors
      · exact ⟨depth, fun _ => rfl⟩
      · obtain ⟨f, actual, rfl⟩ := List.mem_map.mp factors
        exact displayedTerms_factor_underZero C γ zero (input.transitions v listed) (Finset.mem_toList.mp actual)

#print axioms displayedSourceRequest_underZeroAtOrBeyond

end Hilbert16.ExponentialMonomial
