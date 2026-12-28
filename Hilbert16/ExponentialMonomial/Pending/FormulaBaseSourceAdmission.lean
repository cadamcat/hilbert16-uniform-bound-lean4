import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.ExponentialSourceFormSpec
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Finite source terms are admitted by the original base request -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A Faà source word is either empty or one factor word of the jet form, hence
a sublist of the differentiated word.
Source: 04-calculus.tex:356–367,407–452. -/
private theorem exponentialSourceForm_sourceWord_sublist {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ exponentialSourceForm word, p.sourceWord.Sublist word := by
  intro p hp
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
  rcases t with ⟨c, us⟩
  obtain (rfl | hp) := List.mem_cons.mp hp
  · exact List.nil_sublist word
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact expJetForm_mem_sublist word (c, us) ht (us.get i) (List.get_mem us i)

/-- Sums concatenate source lists, products keep Leibniz subwords, and
exponentials keep Faà source words. Atoms stay inside the input formula.
Source: 04-calculus.tex:356–367,407–452. -/
private theorem formulaSourceExpansion_baseScope {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (f : PacketFormula C) :
    ∀ word : List (ComplexDerivativeSlot (n + k)),
      ∀ q ∈ formulaSourceExpansion f word,
        q.atom ∈ f.atoms ∧ q.sourceWord.Sublist word := by
  induction f with
  | constant _ =>
    intro _ _ hq
    cases hq
  | coordinate _ =>
    intro _ _ hq
    cases hq
  | atom a =>
    intro _ q hq
    rcases List.mem_singleton.mp hq with rfl
    exact ⟨List.mem_singleton.mpr rfl, List.Sublist.refl _⟩
  | add f g ihf ihg =>
    intro word q hq
    obtain (hq | hq) := List.mem_append.mp hq
    · obtain ⟨ha, hs⟩ := ihf word q hq
      exact ⟨List.mem_append.mpr (Or.inl ha), hs⟩
    · obtain ⟨ha, hs⟩ := ihg word q hq
      exact ⟨List.mem_append.mpr (Or.inr ha), hs⟩
  | mul f g ihf ihg =>
    intro word q hq
    obtain ⟨uv, huv, hq⟩ := List.mem_flatMap.mp hq
    have huvs := wordSplits_sublist word uv huv
    obtain (hq | hq) := List.mem_append.mp hq
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
      obtain ⟨ha, hs⟩ := ihf uv.1 q0 hq0
      exact ⟨List.mem_append.mpr (Or.inl ha), hs.trans huvs.1⟩
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
      obtain ⟨ha, hs⟩ := ihg uv.2 q0 hq0
      exact ⟨List.mem_append.mpr (Or.inr ha), hs.trans huvs.2⟩
  | inv _ =>
    intro _ _ hq
    cases hq
  | exp f ih =>
    intro word q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨ha, hs⟩ := ih p.sourceWord q0 hq0
    exact ⟨ha, hs.trans (exponentialSourceForm_sourceWord_sublist word p hp)⟩
  | differentiate _ _ =>
    intro _ _ hq
    cases hq

/-- Formula scope identifies every source atom and source subword. Copy the
given original requested-atom certificate and apply Q.derivatives_sublist to
the original requested word. No request enlargement is needed.
Source: 04-calculus.tex:95–109,356–367,407–452. -/
theorem formulaBaseSourceData_exists {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (band : Fin m)
    (f : PacketFormula C) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    (hrequested : ∀ a ∈ f.atoms, RequestedSourceObject Q sign band a)
    (hw : word ∈ Q.derivatives) :
    Nonempty (FormulaBaseSourceData B i sign band (formulaSourceExpansion f word) direction) := by
  refine ⟨{
    requested := ?_
    word_requested := ?_
  }⟩
  · intro t ht
    exact hrequested t.atom (formulaSourceExpansion_baseScope f word t ht).1
  · intro t ht
    exact Q.derivatives_sublist word hw t.sourceWord
      (formulaSourceExpansion_baseScope f word t ht).2

end Hilbert16.ExponentialMonomial
