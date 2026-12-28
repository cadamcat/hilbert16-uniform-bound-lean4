import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveJetFacts
/-! # Projected ordinary tests of a passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

private theorem passiveInputProjection_append_blocks {n q k : ℕ}
    (v : ComplexSpace (n + q)) (f : ComplexSpace k) :
    passiveInputProjection (𝕜 := ℂ) n q k (Fin.append v f) =
      Fin.append (passiveOrdinaryProjection (𝕜 := ℂ) n q v) f := by
  funext j
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
  · simp only [passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
      Fin.addCases_left, Fin.append_left, passiveOrdinaryProjection]
  · simp only [passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
      Fin.addCases_right, Fin.append_right]

private theorem passiveInputProjection_append_append {n q k : ℕ}
    (v : ComplexSpace n) (p : ComplexSpace q) (f : ComplexSpace k) :
    passiveInputProjection (𝕜 := ℂ) n q k (Fin.append (Fin.append v p) f) =
      Fin.append v f := by
  funext j
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
  · simp only [passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
      Fin.addCases_left, Fin.append_left]
  · simp only [passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
      Fin.addCases_right, Fin.append_right]

private theorem passivePull_jet_eq {Tag : Type} {n q k : ℕ}
    (g : LiftedFunction Tag (n + k)) (rep : g.Representative)
    (word : List (ComplexDerivativeSlot ((n + q) + k)))
    (x : ComplexSpace ((n + q) + k)) :
    complexIndependentJet word ((passivePull n q k g).value rep) x =
      complexIndependentJet word
        (g.value rep ∘ passiveInputProjection (𝕜 := ℂ) n q k) x :=
  rfl

private theorem passivePull_jet_at {Tag : Type} {n q k : ℕ}
    (g : LiftedFunction Tag (n + k)) (rep : g.Representative)
    (x : ComplexSpace ((n + q) + k))
    (hx : passiveInputProjection (𝕜 := ℂ) n q k x ∈ g.domain rep) :
    (∀ v, complexIndependentJet (passiveLiftWord n q k v)
        (g.value rep ∘ passiveInputProjection (𝕜 := ℂ) n q k) x =
      complexIndependentJet v (g.value rep)
        (passiveInputProjection (𝕜 := ℂ) n q k x)) ∧
    (∀ w, passiveUnliftWord n q k w = none →
      complexIndependentJet w
        (g.value rep ∘ passiveInputProjection (𝕜 := ℂ) n q k) x = 0) :=
  (passiveJetFacts n q k).2.2 (g.value rep) (g.domain rep) (g.domain_open rep)
    (g.smooth rep) x hx

private theorem passiveLift_of_unlift {n q k : ℕ}
    {w : List (ComplexDerivativeSlot ((n + q) + k))}
    {v : List (ComplexDerivativeSlot (n + k))}
    (hv : passiveUnliftWord n q k w = some v) :
    passiveLiftWord n q k v = w :=
  (passiveJetFacts n q k).2.1 w v hv

private theorem passiveLiftedJet_some (n q k : ℕ)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (v : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hv : passiveUnliftWord n q k w = some v) :
    passiveLiftedJet n q k J w z = J v z := by
  simp [passiveLiftedJet, hv]

private theorem passiveLiftedJet_none (n q k : ℕ)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (w : List (ComplexDerivativeSlot ((n + q) + k))) (z : ℂ)
    (hv : passiveUnliftWord n q k w = none) :
    passiveLiftedJet n q k J w z = 0 := by
  simp [passiveLiftedJet, hv]

private theorem passiveLiftedJet_nil (n q k : ℕ)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ) (z : ℂ) :
    passiveLiftedJet n q k J [] z = J [] z := by
  simp [passiveLiftedJet, passiveUnliftWord]

private theorem passiveLiftedJet_pointwise (n q k : ℕ)
    (J J' : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ) (z : ℂ)
    (h : ∀ v, J v z = J' v z)
    (w : List (ComplexDerivativeSlot ((n + q) + k))) :
    passiveLiftedJet n q k J w z = passiveLiftedJet n q k J' w z := by
  match hU : passiveUnliftWord n q k w with
  | some v =>
    rw [passiveLiftedJet_some n q k J w v z hU, passiveLiftedJet_some n q k J' w v z hU]
    exact h v
  | none =>
    rw [passiveLiftedJet_none n q k J w z hU, passiveLiftedJet_none n q k J' w z hU]

/-- The projection of an ordinary test is holomorphic, real-symmetric, agrees
with the projected real reference and returns to the old germ; preimages of
open neighborhoods of the old germ are open neighborhoods of the extended germ;
the input projection acts blockwise on appended inputs; an evaluation of a
pulled function is represented by the old representatives along the projected
inputs (lifted words), and an old evaluation gives one of the pulled function
with the jets `passiveLiftedJet` (use `passiveJetFacts`).
Source: 04-calculus.tex:40–42 (ordinary tests), 1089–1144. -/
theorem passivePushFacts (n q k : ℕ) : PassivePushFacts n q k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b r N O
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((passiveOrdinaryProjection (𝕜 := ℂ) n q).analyticOnNhd
        (univ : Set (ComplexSpace (n + q)))).comp O.holomorphic (mapsTo_univ _ _)
    · intro z hz hstar
      funext j
      simp only [passiveOrdinaryProjection, coordinateSelector_apply]
      exact congrFun (O.real_symmetric z hz hstar) (Fin.castAdd q j)
    · intro u hu
      funext j
      simp only [passiveOrdinaryProjection, coordinateSelector_apply]
      exact congrFun (O.real_agreement u hu) (Fin.castAdd q j)
    · exact ((passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.tendsto'
        (fun j => ((Fin.append b r) j : ℂ)) (fun j => (b j : ℂ))
        (passiveOrdinaryProjection_append_cast b r)).comp O.return_to_germ
  · intro b r W hW hb
    exact ⟨hW.preimage (passiveOrdinaryProjection (𝕜 := ℝ) n q).continuous,
      by simpa [mem_preimage, passiveOrdinaryProjection_point] using hb⟩
  · exact passiveInputProjection_append_blocks
  · intro Tag g D input input' hinput V z hz
    rcases V.locally_represented z hz with ⟨W, rep, hW, hzW, htag, hloc⟩
    refine ⟨W, rep, hW, hzW, htag, ?_⟩
    intro w hw
    have hmem' : input' w ∈ (passivePull n q k g).domain rep := (hloc w hw).1
    have hmem : input w ∈ g.domain rep := by
      change passiveInputProjection (𝕜 := ℂ) n q k (input' w) ∈ g.domain rep at hmem'
      rw [hinput w] at hmem'
      exact hmem'
    refine ⟨hmem, ?_⟩
    intro word
    have hx : passiveInputProjection (𝕜 := ℂ) n q k (input' w) ∈ g.domain rep := by
      rw [hinput w]
      exact hmem
    rw [(hloc w hw).2 (passiveLiftWord n q k word),
      passivePull_jet_eq g rep (passiveLiftWord n q k word) (input' w),
      (passivePull_jet_at g rep (input' w) hx).1 word, hinput w]
  · intro Tag g D input input' hinput V z hz
    rcases V.locally_represented z hz with ⟨W, rep, hW, hzW, htag, hloc⟩
    refine ⟨W, rep, hW, hzW, htag, ?_⟩
    intro w hw
    have hmem : input w ∈ g.domain rep := (hloc w hw).1
    refine ⟨?_, ?_⟩
    · change passiveInputProjection (𝕜 := ℂ) n q k (input' w) ∈ g.domain rep
      rw [hinput w]
      exact hmem
    · intro word
      have hx : passiveInputProjection (𝕜 := ℂ) n q k (input' w) ∈ g.domain rep := by
        rw [hinput w]
        exact hmem
      match hU : passiveUnliftWord n q k word with
      | some v =>
        rw [passiveLiftedJet_some n q k V.jet word v w hU, (hloc w hw).2 v, ← hinput w,
          ← (passivePull_jet_at g rep (input' w) hx).1 v, passiveLift_of_unlift hU,
          ← passivePull_jet_eq g rep word (input' w)]
      | none =>
        rw [passiveLiftedJet_none n q k V.jet word w hU,
          passivePull_jet_eq g rep word (input' w)]
        exact ((passivePull_jet_at g rep (input' w) hx).2 word hU).symm
  · exact passiveLiftedJet_nil n q k
  · exact passiveLiftedJet_pointwise n q k
  · exact passiveInputProjection_append_append

end Hilbert16.OrdinaryPacketPackages
