import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticLeaf
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
/-! # Retesting an analytic function of the ordinary coordinates -/

noncomputable section

namespace Hilbert16.CleanRoom.OrdinaryAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {n N : ℕ} {b : Space n} {b' : Space N}

/-- The ordinary analytic datum contains the germ point. -/
theorem Datum.center_mem (L : Datum n b) : complexify b ∈ L.domain :=
  L.ball (Metric.mem_closedBall_self (mul_pos two_pos L.radius_pos).le)

/-- Pull back the real function, its holomorphic representative and its
domain along the retained ordinary coordinates.
Source: `04-calculus.tex:1121–1133`. -/
def Datum.pullbackCoordinates (L : Datum n b) (p : Fin n ↪ Fin N)
    (base : (fun i => b' (p i)) = b) : Datum N b' := by
  let r : Space N →L[ℝ] Space n := coordinateSelector p
  let c : ComplexSpace N →L[ℂ] ComplexSpace n := coordinateSelector p
  have realBase : r b' = b := base
  have complexBase : c (complexify b') = complexify b :=
    funext fun i => congrArg Complex.ofReal (congrFun base i)
  have real : AnalyticAt ℝ (L.real ∘ r) b' := by
    apply AnalyticAt.comp _ (r.analyticAt b')
    rw [realBase]
    exact L.real_analytic
  have center : complexify b' ∈ c ⁻¹' L.domain := by
    change c (complexify b') ∈ L.domain
    rw [complexBase]
    exact L.center_mem
  have hol : AnalyticOnNhd ℂ (L.value ∘ c) (c ⁻¹' L.domain) :=
    L.analytic.comp (c.analyticOnNhd _) (fun _ hx => hx)
  have tend : Tendsto r (𝓝 b') (𝓝 b) := by
    simpa only [realBase] using r.continuous.tendsto b'
  have agree : ∀ᶠ t in 𝓝 b', (L.value ∘ c) (complexify t) = ((L.real ∘ r) t : ℂ) :=
    tend.eventually L.germ
  exact ofLeaf (L.real ∘ r) (L.value ∘ c) (c ⁻¹' L.domain) real
    (L.domain_open.preimage c.continuous) center hol agree

private theorem Datum.core_ordinary {Tag : Type} {m k : ℕ} {F : FlagSignature m k}
    (L : Datum n b) (K : PacketCore Tag F n b)
    (inside : ∀ x ∈ K.realDomain, realOrdinaryMap n k x ∈ L.domain) :
    RootExpression.ordinary L.real L.value L.real_analytic (L.core K inside) := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro sign
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm).coeff
      (0 : Retest.FlagExponent m) = _
    rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_left rfl]
    rfl
  · intro sign ν ne
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm).coeff ν = 0
    rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_right ne]

open Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

private theorem Datum.core_unusedFamily {Tag : Type} {m k : ℕ} {F : FlagSignature m k}
    (L : Datum n b) (K : PacketCore Tag F n b)
    (inside : ∀ x ∈ K.realDomain, realOrdinaryMap n k x ∈ L.domain) (j : Fin m) :
    UnusedFamily (L.core K inside).coefficientFamily L.domain j := by
  refine UnusedFamily.of_core (L.core K inside) (fun _ _ absent => (absent rfl).elim) ?_ ?_ ?_
  · intro _ sign α c known r s x _ _ _
    have zero : c = 0 := known
    subst c
    change L.leafValue k (PacketLabel.child j α 0) x =
      if (0 : ℝ) = 0 then L.leafValue k ⟨j.castSucc, α⟩ x else 0
    rw [ite_eq_left rfl]
    exact (L.leafValue_zero_child j α x).symm
  · intro _ sign α _
    refine ⟨L.coefficient sign (zeroExtension j α), subset_rfl, ?_⟩
    intro r x _ _
    have zero : zeroExtension j α = 0 ↔ α = 0 := by
      constructor
      · intro same
        have before := congrArg (fun ν => PacketLabel.takePrefix ν j) same
        rw [takePrefix_zeroExtension] at before
        exact before
      · rintro rfl
        funext i
        simp [zeroExtension]
    change (if α = 0 then L.value (ordinaryProjection x) else 0) =
      if zeroExtension j α = 0 then L.value (ordinaryProjection x) else 0
    simp only [zero]
  · intro _ sign ν nonzero
    apply (L.core K inside).tree.absent_leaf sign ν j
    change ν j ∉ ({0} : Set ℝ)
    exact fun h => nonzero (Set.mem_singleton_iff.mp h)

end Hilbert16.CleanRoom.OrdinaryAnalytic

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.PacketCalculus
open OrdinaryAnalytic

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

end Hilbert16.CleanRoom.Refinement

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.PacketCalculus
open Joint JointGrowth OrdinaryAnalytic
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {O : Set (ComplexSpace S.ordinaryCount)}

end Hilbert16.CleanRoom.Refinement
