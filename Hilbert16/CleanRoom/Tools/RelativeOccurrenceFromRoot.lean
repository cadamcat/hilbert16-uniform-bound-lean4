import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRelative
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.RelativePrimitiveReads
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Relative rebuilding by the finite occurrence tree

Two insertions of a fixed primitive expression use commuting
retained ordinary and scale positions. Relative rebuilding of
the given tree reduces to the individual primitive occurrence
tests and the relative chart readings at the actual operands.
Source: `04-calculus.tex:1107–1144`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {Tag T₁ T₂ : Type} {m n k m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
  {F : FlagSignature m k} {b : Space n} {F₁ : FlagSignature m₁ k₁} {b₁ : Space n₁}
  {F₂ : FlagSignature m₂ k₂} {b₂ : Space n₂} {C : RealFlagCoordinates F n b}
  (D₁ : RealFlagCoordinates F₁ n₁ b₁) (D₂ : RealFlagCoordinates F₂ n₂ b₂)
  (node₁ : Fin m ↪o Fin m₁) (node₂ : Fin m ↪o Fin m₂) (node : Fin m₁ ↪o Fin m₂)
  (free₁ : Fin k ↪o Fin k₁) (free₂ : Fin k ↪o Fin k₂) (free : Fin k₁ ↪o Fin k₂)
  (ord₁ : Fin n ↪ Fin n₁) (ord₂ : Fin n ↪ Fin n₂) (ord : Fin n₁ ↪ Fin n₂)
  (π₁ : Space (n₁+k₁) → Space (n+k)) (π₂ : Space (n₂+k₂) → Space (n+k))
  (π : Space (n₂+k₂) → Space (n₁+k₁))
  (proj₁ : ComplexSpace (n₁+k₁) → ComplexSpace (n+k))
  (proj₂ : ComplexSpace (n₂+k₂) → ComplexSpace (n+k))
  (erase₁ : Fin (m+1) → T₁ → FlagLift F) (erase₂ : Fin (m+1) → T₂ → FlagLift F)
  (oldClock newClock : ℕ → ℕ)

private theorem extension_comp {a b c : ℕ} (e : Fin a ↪o Fin b) (f : Fin b ↪o Fin c) (g : Fin a ↪o Fin c)
    (same : ∀ i, f (e i) = g i) (γ : Space a) :
    extendScaleCoefficient f (extendScaleCoefficient e γ) = extendScaleCoefficient g γ := by
  funext j
  by_cases kept : j ∈ range g
  · obtain ⟨i,rfl⟩ := kept
    rw [extendScaleCoefficient_old g γ,← same,extendScaleCoefficient_old,extendScaleCoefficient_old]
  · rw [extendScaleCoefficient_new g γ j kept]
    by_cases prior : j ∈ range f
    · obtain ⟨i,rfl⟩ := prior
      rw [extendScaleCoefficient_old]
      apply extendScaleCoefficient_new
      rintro ⟨l,rfl⟩
      exact kept ⟨l,(same l).symm⟩
    · exact extendScaleCoefficient_new f _ _ prior

private theorem coordinate_congr {i j : Fin n₂} (eq : i = j)
    {Z : PacketCore T₂ F₂ n₂ b₂} {result : Presented T₂ D₂}
    (h : result.1 = .coordinate i ∧ RootExpression.ordinary (fun t => t i) (fun z => z i)
      ((ContinuousLinearMap.proj i : Space n₂ →L[ℝ] ℝ).analyticAt b₂) Z) :
    result.1 = .coordinate j ∧ RootExpression.ordinary (fun t => t j) (fun z => z j)
      ((ContinuousLinearMap.proj j : Space n₂ →L[ℝ] ℝ).analyticAt b₂) Z := by
  subst j
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- All nonprimitive operations of the relative expression are
assembled from the actual original root tests. The selected reference sequence lies in the actual common room
of each primitive operand. -/
theorem relativeRebuild_of_rootTests
    (nodeComp : ∀ i, node (node₁ i) = node₂ i) (ordComp : ∀ i, ord (ord₁ i) = ord₂ i)
    (projectComp : ∀ x, π₁ (π x) = π₂ x)
    (projection : ∀ x, π x = Fin.append (fun j => x (Fin.castAdd k₂ (ord j)))
      (fun j => x (Fin.natAdd n₂ (free j))))
    (kept : ∀ i, node (F₁.freeNode i) = F₂.freeNode (free i)) (base : b₂ ∘ ord = b₁)
    (oldStrict : StrictMono oldClock) (newStrict : StrictMono newClock)
    (admitted : ∀ᶠ q in atTop, π (D₂.reference (newClock q)) ∈ D₁.domain)
    (near : Tendsto (fun q => dist (π (D₂.reference (newClock q))) (D₁.reference (oldClock q))) atTop (𝓝 0))
    {f : RootExpression C} {Q : PacketCore Tag F n b} {w : Occurrences Tag f}
    {Q₁ : PacketCore T₁ F₁ n₁ b₁} {Q₂ : PacketCore T₂ F₂ n₂ b₂}
    {result₁ : Presented T₁ D₁} {result₂ : Presented T₂ D₂}
    (old : rebuild D₁ node₁ free₁ ord₁ π₁ proj₁ erase₁ f Q w Q₁ result₁)
    (new : rebuild D₂ node₂ free₂ ord₂ π₂ proj₂ erase₂ f Q w Q₂ result₂)
    (references : ∀ᶠ q in atTop, D₂.reference (newClock q) ∈ Q₂.realDomain) :
    relativeRebuild D₂ node free ord π oldClock newClock result₁.1 Q₁ result₁.2 Q₂ result₂ := by
  induction f generalizing Q Q₁ Q₂ result₁ result₂ with
  | primitive model input word =>
    exact relative_primitive_of_root_tests D₁ D₂ node₁ node₂ node free₁ free₂ free ord₁ ord₂ ord π₁ π₂ π proj₁ proj₂ erase₁ erase₂
      oldClock newClock input word Q w Q₁ Q₂ result₁ result₂ old new nodeComp ordComp projectComp projection kept base
      oldStrict newStrict references admitted near
  | coordinate i =>
    rcases result₁ with ⟨f₁,w₁⟩
    obtain ⟨rfl,_⟩ := old
    change result₂.1 = .coordinate (ord (ord₁ i)) ∧ _
    exact coordinate_congr D₂ (ordComp i).symm new
  | monomial γ =>
    rcases result₁ with ⟨f₁,w₁⟩
    obtain ⟨rfl,_⟩ := old
    change result₂.1 = .monomial (extendScaleCoefficient node (extendScaleCoefficient node₁ γ)) ∧ _
    rw [extension_comp node₁ node node₂ nodeComp]
    exact new
  | analytic g G U real op base hol germ =>
    rcases result₁ with ⟨f₁,w₁⟩
    rcases result₂ with ⟨f₂,w₂⟩
    cases f₁ <;> try exact old.1.elim
    cases f₂ <;> try exact new.1.elim
    rename_i g₁ G₁ U₁ real₁ op₁ base₁ hol₁ germ₁ g₂ G₂ U₂ real₂ op₂ base₂ hol₂ germ₂
    obtain ⟨eq₁,ceq₁,deq₁⟩ := old.1
    obtain ⟨eq₂,ceq₂,deq₂⟩ := new.1
    have ordinary : (fun t : Space n₂ => g₁ (t ∘ ord)) = fun t => g (t ∘ ord₂) := by
      rw [eq₁]
      funext t
      exact congrArg g (funext fun i => congrArg t (ordComp i))
    have complex : (fun t : ComplexSpace n₂ => G₁ (t ∘ ord)) = fun t => G (t ∘ ord₂) := by
      rw [ceq₁]
      funext t
      exact congrArg G (funext fun i => congrArg t (ordComp i))
    have domain : (fun t : ComplexSpace n₂ => t ∘ ord) ⁻¹' U₁ = (fun t => t ∘ ord₂) ⁻¹' U := by
      rw [deq₁]
      ext t
      change ((t ∘ ord) ∘ ord₁) ∈ U ↔ t ∘ ord₂ ∈ U
      rw [show (t ∘ ord) ∘ ord₁ = t ∘ ord₂ from funext fun i => congrArg t (ordComp i)]
    refine ⟨⟨eq₂.trans ordinary.symm,ceq₂.trans complex.symm,deq₂.trans domain.symm⟩,?_⟩
    obtain ⟨hg,ordinaryNew,inside⟩ := new.2
    have hg' : AnalyticAt ℝ (fun t : Space n₂ => g₁ (t ∘ ord)) b₂ := ordinary.symm ▸ hg
    refine ⟨hg',?_,?_⟩
    · simpa only [ordinary,complex] using ordinaryNew
    · intro r x hx
      rw [deq₁]
      change (fun i => x (Fin.castAdd k₂ (ord (ord₁ i)))) ∈ U
      simpa only [ordComp] using inside r x hx
  | polynomial p fs ih =>
    obtain ⟨Y₁,gs₁,children₁,eq₁,joint₁,together₁,comp₁⟩ := old
    obtain ⟨Y₂,gs₂,children₂,eq₂,joint₂,together₂,comp₂⟩ := new
    subst result₁ result₂
    refine ⟨Y₂,gs₂,children₂,rfl,joint₂,together₂,fun i => ?_⟩
    exact ih i (comp₁ i).1 (comp₂ i).1 (references.mono fun _ hx => joint₂.1 i hx)

#print axioms relativeRebuild_of_rootTests

end Hilbert16.CleanRoom.Joint
