import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.OrdinaryProducers.SectionPlan
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
/-!
# Ordinary tests along the zero section

The free path is unchanged. The ordinary value is read on the section, so
the inserted coordinate stays at zero and the retained coordinates keep
their jets. The input of the thickened test is the old input sent through
the zero section.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {m n k : ℕ}

theorem realJet_const_zero (a : ℕ) :
    realJet a (fun _ : ℝ => (0 : ℂ)) = fun _ => (0 : ℂ) := by
  ext u
  simp [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]

/-- Send an ordinary test into the room one dimension higher. -/
def thickenOrdinaryTest {n N : ℕ} (T : OrdinaryTest n (0 : Space n) N) :
    OrdinaryTest (n + 1) (0 : Space (n + 1)) N where
  domain := T.domain
  domain_open := T.domain_open
  value := fun z => complexOrdinarySection n (T.value z)
  holomorphic :=
    ((complexOrdinarySection n).analyticOnNhd (univ : Set (ComplexSpace n))).comp
      T.holomorphic (mapsTo_univ _ _)
  real_symmetric := by
    intro z hz hzstar
    funext j
    have hsym := congrFun (T.real_symmetric z hz hzstar)
    simp only [complexOrdinarySection_apply]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Fin.snoc_last]
    · simpa [Fin.snoc_castSucc] using hsym i
  start := T.start
  halfWidth := T.halfWidth
  halfWidth_positive := T.halfWidth_positive
  forward_domain := T.forward_domain
  real_reference := fun u => ordinaryZeroSection n (T.real_reference u)
  real_agreement := by
    intro u hu
    rw [T.real_agreement u hu, complexOrdinarySection_ofReal]
  return_to_germ := by
    have hlim : Tendsto (fun u : ℝ => complexOrdinarySection n (T.value u)) atTop
        (𝓝 (complexOrdinarySection n (fun j => ((0 : Space n) j : ℂ)))) :=
      ((complexOrdinarySection n).continuous.tendsto _).comp T.return_to_germ
    have h0 : complexOrdinarySection n (fun j => ((0 : Space n) j : ℂ)) =
        fun j => ((0 : Space (n + 1)) j : ℂ) := by
      rw [complexOrdinarySection_ofReal, ordinaryZeroSection_zero]
    exact h0 ▸ hlim
  slow_jets := by
    intro j a ha hN
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hfun :
          (fun u => (ordinaryZeroSection n (T.real_reference u) (Fin.last n) : ℂ)) =
            fun _ => (0 : ℂ) := by
        funext u
        rw [ordinaryZeroSection_apply]
        simp [Fin.snoc_last]
      rw [hfun, realJet_const_zero]
      exact tendsto_const_nhds
    · have hfun :
          (fun u => (ordinaryZeroSection n (T.real_reference u) i.castSucc : ℂ)) =
            fun u => (T.real_reference u i : ℂ) := by
        funext u
        rw [ordinaryZeroSection_apply]
        simp [Fin.snoc_castSucc]
      simpa [hfun] using T.slow_jets i a ha hN

theorem thickenOrdinaryTest_value {n N : ℕ}
    (T : OrdinaryTest n (0 : Space n) N) (z : ℂ) :
    (thickenOrdinaryTest T).value z = complexOrdinarySection n (T.value z) :=
  rfl

/-- Send a packet test to the thickened request. The free path is copied. -/
def thickenPacketTest {F : FlagSignature m k}
    {R : PacketRequest m n k (0 : Space n)}
    (T : PacketTest F n (0 : Space n) R) :
    PacketTest F (n + 1) (0 : Space (n + 1)) (thickenPacketRequest R) where
  path := T.path
  ordinary := thickenOrdinaryTest T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := by
    simpa [thickenPacketRequest] using T.geometry_order
  side_weight_guard := by
    simpa [thickenPacketRequest] using T.side_weight_guard
  join_epsilon_guard := by
    simpa [thickenPacketRequest] using T.join_epsilon_guard
  full_ordinary_range := by
    intro sign j z hz _
    obtain ⟨hdom, hval⟩ := T.room_ordinary_range hz
    refine ⟨hdom, ?_⟩
    change complexOrdinarySection n (T.ordinary.value z) ∈
      (thickenOrdinaryRoom R.ordinary).larger
    rw [← mem_preimage]
    change T.ordinary.value z ∈
      (pullbackOrdinaryRoom (thickenOrdinaryRoom R.ordinary)).larger
    rw [pullback_thicken_larger]
    exact hval
  backstep_room := by
    simpa [thickenPacketRequest, thickenOrdinaryTest] using T.backstep_room
  path_backstep := by
    simpa [thickenPacketRequest] using T.path_backstep
  geometry_backstep := T.geometry_backstep

theorem thickenPacketTest_input {F : FlagSignature m k}
    {R : PacketRequest m n k (0 : Space n)}
    (T : PacketTest F n (0 : Space n) R) (z : ℂ) :
    (thickenPacketTest T).input z = complexZeroSection n k (T.input z) := by
  funext i
  rw [show (thickenPacketTest T).input z =
      Fin.append ((thickenOrdinaryTest T.ordinary).value z)
        (fun j => Complex.exp (T.path.freeLog z j)) from rfl]
  rw [show T.input z =
      Fin.append (T.ordinary.value z) (fun j => Complex.exp (T.path.freeLog z j)) from rfl]
  rw [thickenOrdinaryTest_value, complexOrdinarySection_apply, complexZeroSection_apply]
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left, Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.append_left]
  · rw [Fin.append_right, Fin.append_right, Fin.append_right]

#print axioms realJet_const_zero
#print axioms thickenOrdinaryTest
#print axioms thickenOrdinaryTest_value
#print axioms thickenPacketTest
#print axioms thickenPacketTest_input

end Hilbert16.OrdinaryProducers
