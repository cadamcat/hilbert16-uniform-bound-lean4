import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.CoefficientFiber
/-!
# Composition of actual cofinal packet restrictions

Every target retains a literal tail in a cofinal restriction, with the
same sampled logarithms, backgrounds, lifts and saturated flag. This
allows two successive packet constructions to retain the original
target cofinality.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D E : PacketCore Tag F n b}

/-- Reidentifying the same lifted function retains the actual sample. -/
def rewriteRepresentative {d : ℕ} {f g : LiftedFunction Tag d}
    {lift : Tag} {x : ComplexSpace d} (h : f = g) (r : RepresentativeAt f lift x) :
    RepresentativeAt g lift x := h ▸ r

theorem rewriteRepresentative_value {d : ℕ} {f g : LiftedFunction Tag d}
    {lift : Tag} {x : ComplexSpace d} (h : f = g) (r : RepresentativeAt f lift x) :
    (rewriteRepresentative h r).value = r.value := by
  cases h
  rfl

/-- A smaller finite ordinary room is also a target of the larger room,
without changing any point or selected representative. -/
def packetTargets_weaken {O Q : PacketRequest m n k b} (T : PacketTargets C Q)
    (inside : Q.ordinary.smaller ⊆ O.ordinary.smaller) : PacketTargets C O :=
  { T with ordinary_range := fun a => inside (T.ordinary_range a) }

/-- A literal admitted tail is a genuine target of the restricted packet.
Its logarithm and background samples are the original samples themselves.
Source: `04-calculus.tex:280–313,623–650`. -/
def packetTargets_restrict_tail (H : PacketRestriction C D)
    {O Q : PacketRequest m n k b} (T : PacketTargets C Q)
    (inside : Q.ordinary.smaller ⊆ O.ordinary.smaller) (N : ℕ)
    (hN : ∀ a, T.point (a + N) ∈ D.realDomain) : PacketTargets D O where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point a := T.point (a + N)
  point_admissible := hN
  lift a := T.lift (a + N)
  lift_real := by intro a; rw [H.lift]; exact T.lift_real _
  central := by
    intro a
    rw [T.lift_real, ← H.lift]
    exact D.realCentral _ (hN a)
  logarithm a i := rewriteRepresentative
    (congrArg (fun L => L true T.firstBand i) H.logarithm.symm) (T.logarithm (a + N) i)
  background a i := rewriteRepresentative
    (congrArg (fun B => B true T.firstBand i) H.background.symm) (T.background (a + N) i)
  logarithm_real := by
    intro a i
    rw [rewriteRepresentative_value]
    exact T.logarithm_real _ i
  background_real := by
    intro a i
    rw [rewriteRepresentative_value]
    exact T.background_real _ i
  ordinary_range a := inside (T.ordinary_range (a + N))
  flag := T.flag.tail N
  flag_saturated := T.flag_saturated.tail N
  flag_scale := by
    intro a i
    rw [rewriteRepresentative_value]
    exact T.flag_scale _ i
  flag_background := by
    intro a i
    rw [rewriteRepresentative_value]
    exact T.flag_background _ i

/-- Successive cofinal restrictions preserve every original finite
request and every original actual target, rather than only selected
regime witnesses. Source: `04-calculus.tex:280–313,623–650`. -/
theorem packetRestriction_comp (H : PacketRestriction C D) (K : PacketRestriction D E) :
    PacketRestriction C E where
  backgroundAtlas := K.backgroundAtlas.trans H.backgroundAtlas
  background := K.background.trans H.background
  logarithm := K.logarithm.trans H.logarithm
  lift := K.lift.trans H.lift
  real_subset := K.real_subset.trans H.real_subset
  cofinal := by
    intro O
    obtain ⟨O₁, hO₁, hD⟩ := H.cofinal O
    obtain ⟨O₂, hO₂, hE⟩ := K.cofinal O₁
    refine ⟨O₂, requestRefines_trans hO₁ hO₂, fun T => ?_⟩
    rcases hO₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, hsmall, _⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hD (packetTargets_weaken T hsmall))
    let U := packetTargets_restrict_tail (O := O₂) H T Subset.rfl N
      (fun a => hN (a + N) (by omega))
    obtain ⟨A, hA⟩ := eventually_atTop.mp (hE U)
    refine eventually_atTop.mpr ⟨A + N, fun a ha => ?_⟩
    have h := hA (a - N) (by omega)
    change T.point ((a - N) + N) ∈ E.realDomain at h
    rwa [Nat.sub_add_cancel (by omega : N ≤ a)] at h

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.rewriteRepresentative_value
#print axioms Hilbert16.EliminationCharts.packetTargets_weaken
#print axioms Hilbert16.EliminationCharts.packetTargets_restrict_tail
#print axioms Hilbert16.EliminationCharts.packetRestriction_comp
