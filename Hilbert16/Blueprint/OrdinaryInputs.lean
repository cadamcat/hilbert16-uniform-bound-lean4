import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.RetestableFields
/-! # Ordinary coordinates and changes of independent ordinary inputs -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Elimination
open scoped Topology

/-- A finite coordinate selector is a continuous linear map. -/
def coordinateSelector {𝕜 : Type} [NormedField 𝕜] {a d : ℕ} (index : Fin d → Fin a) :
    (Fin a → 𝕜) →L[𝕜] (Fin d → 𝕜) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (index j)

@[simp] theorem coordinateSelector_apply {𝕜 : Type} [NormedField 𝕜] {a d : ℕ}
    (index : Fin d → Fin a) (x : Fin a → 𝕜) (j : Fin d) :
    coordinateSelector index x j = x (index j) := rfl

/-- Pullback retains the representative and its actual lift; domains are
the full inverse images of the original open domains. -/
def LiftedFunction.linearPullback {Tag : Type} {d e : ℕ}
    (L : ComplexSpace e →L[ℂ] ComplexSpace d) (f : LiftedFunction Tag d) :
    LiftedFunction Tag e where
  Representative := f.Representative
  tag := f.tag
  domain := fun r => L ⁻¹' f.domain r
  domain_open := fun r => (f.domain_open r).preimage L.continuous
  value := fun r x => f.value r (L x)
  smooth := fun r => (f.smooth r).comp (L.restrictScalars ℝ).contDiff.contDiffOn
    (fun _ hx => hx)
  overlap := fun _ _ h _ hx => f.overlap _ _ h hx

@[simp] theorem LiftedFunction.linearPullback_id {Tag : Type} {d : ℕ}
    (f : LiftedFunction Tag d) :
    LiftedFunction.linearPullback (ContinuousLinearMap.id ℂ (ComplexSpace d)) f = f := by
  cases f
  rfl

/-- Added ordinary variables occur before the retained free coordinates. -/
def passiveInputIndex (n q k : ℕ) : Fin (n + k) → Fin ((n + q) + k) :=
  Fin.addCases (fun j => Fin.castAdd k (Fin.castAdd q j))
    (fun j => Fin.natAdd (n + q) j)

def passiveOrdinaryProjection {𝕜 : Type} [NormedField 𝕜] (n q : ℕ) :
    (Fin (n + q) → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  coordinateSelector (Fin.castAdd q)

def passiveInputProjection {𝕜 : Type} [NormedField 𝕜] (n q k : ℕ) :
    (Fin ((n + q) + k) → 𝕜) →L[𝕜] (Fin (n + k) → 𝕜) :=
  coordinateSelector (passiveInputIndex n q k)

/-- Insert any independent passive values without changing an old input. -/
def passiveInputInsert {𝕜 : Type} (n q k : ℕ) (x : Fin (n + k) → 𝕜)
    (v : Fin q → 𝕜) : Fin ((n + q) + k) → 𝕜 :=
  Fin.append (Fin.append (fun j => x (Fin.castAdd k j)) v)
    (fun j => x (Fin.natAdd n j))

@[simp] theorem passiveInputProjection_insert {𝕜 : Type} [NormedField 𝕜]
    (n q k : ℕ) (x : Fin (n + k) → 𝕜) (v : Fin q → 𝕜) :
    passiveInputProjection n q k (passiveInputInsert n q k x v) = x := by
  funext j
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    simp [passiveInputProjection, passiveInputIndex, passiveInputInsert]

@[simp] theorem passiveOrdinaryProjection_point {n q : ℕ} (b : Space n) (r : Space q) :
    passiveOrdinaryProjection n q (Fin.append b r) = b := by
  funext j
  simp [passiveOrdinaryProjection]

def ordinaryPermutationPoint {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Space n) : Space n :=
  fun j => b (σ.symm j)

def ordinaryPermutationInputIndex {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fin (n + k) → Fin (n + k) :=
  Fin.addCases (fun j => Fin.castAdd k (σ j)) (fun j => Fin.natAdd n j)

def ordinaryPermutationInput {𝕜 : Type} [NormedField 𝕜] {n : ℕ} (k : ℕ)
    (σ : Equiv.Perm (Fin n)) : (Fin (n + k) → 𝕜) →L[𝕜] (Fin (n + k) → 𝕜) :=
  coordinateSelector (ordinaryPermutationInputIndex k σ)

@[simp] theorem ordinaryPermutationPoint_base {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Space n) : coordinateSelector σ (ordinaryPermutationPoint σ b) = b := by
  funext j
  simp [ordinaryPermutationPoint]

@[simp] theorem ordinaryPermutationInput_inverse {𝕜 : Type} [NormedField 𝕜] {n : ℕ}
    (k : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin (n + k) → 𝕜) :
    ordinaryPermutationInput k σ (ordinaryPermutationInput k σ.symm x) = x := by
  funext j
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    simp [ordinaryPermutationInput, ordinaryPermutationInputIndex]

/-- The actual ordinary coordinate has the same flag, cofinal real domain,
literal independent raw functions, and only its canonical ordinary leaf.
Source: 04-calculus.tex:210–241,245–285,623–652. -/
def OrdinaryCoordinatePacket {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (j : Fin n)
    (Q : RealPacketField Tag F n b) : Prop := by
  classical
  exact SamePacketFlag P Q ∧ Q.Positive ∧
    (∀ x ∈ Q.core.realDomain, Q.value x = x (Fin.castAdd k j)) ∧
    (∀ r x, x ∈ Q.core.central.domain r → Q.core.central.value r x = x (Fin.castAdd k j)) ∧
    (∀ sign α r x, x ∈ (Q.core.raw sign α).domain r →
      (Q.core.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k j) else 0) ∧
    (∀ sign, (Q.core.tree.array sign).coeff 0 =
      realCoefficientGerm (fun t : Space n => t j)
        ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)) ∧
    (∀ sign ν, ν ≠ 0 → (Q.core.tree.array sign).coeff ν = 0) ∧
    (∀ R : PacketRequest m n k b, ∃ R' : PacketRequest m n k b,
      R.Refines R' ∧ ∀ T : PacketTargets P.core R', ∀ᶠ a in atTop,
        T.point a ∈ Q.core.realDomain) ∧
    Q.core.PrimitiveLift = P.core.PrimitiveLift ∧
      ∀ t, HEq (Q.core.primitiveLift t) (P.core.primitiveLift t)

end Hilbert16.Blueprint
