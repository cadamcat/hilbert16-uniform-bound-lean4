import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # General affine changes of independent ordinary inputs -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Elimination
open scoped Topology

/-- Extend a real linear ordinary map to its complex matrix. -/
def complexOrdinaryLinear {n : ℕ} (L : Space n →L[ℝ] Space n) :
    ComplexSpace n →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin n, (L (Pi.single j 1) i : ℂ) • ContinuousLinearMap.proj j

@[simp] theorem complexOrdinaryLinear_apply {n : ℕ}
    (L : Space n →L[ℝ] Space n) (z : ComplexSpace n) (i : Fin n) :
    complexOrdinaryLinear L z i = ∑ j, (L (Pi.single j 1) i : ℂ) * z j := by
  simp [complexOrdinaryLinear, ContinuousLinearMap.sum_apply, Finset.sum_apply]

/-- The complex extension agrees exactly on real inputs. -/
theorem complexOrdinaryLinear_real {n : ℕ} (L : Space n →L[ℝ] Space n)
    (x : Space n) :
    complexOrdinaryLinear L (fun j => (x j : ℂ)) = fun j => (L x j : ℂ) := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, apply_ite]
  ext i
  have hL : L x = ∑ j : Fin n, x j • L (Pi.single j 1) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul]
  rw [complexOrdinaryLinear_apply, hL]
  simp [Finset.sum_apply, mul_comm]

@[simp] theorem complexOrdinaryLinear_id {n : ℕ} :
    complexOrdinaryLinear (ContinuousLinearMap.id ℝ (Space n)) =
      ContinuousLinearMap.id ℂ (ComplexSpace n) := by
  ext z i
  simp [complexOrdinaryLinear_apply, Pi.single_apply, apply_ite]

/-- Apply the ordinary linear part and retain every independent free slot. -/
def ordinaryBlockLinear {𝕜 : Type} [NontriviallyNormedField 𝕜] {n : ℕ} (k : ℕ)
    (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    (Fin (n + k) → 𝕜) →L[𝕜] (Fin (n + k) → 𝕜) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => (ContinuousLinearMap.proj i).comp
      (L.comp (coordinateSelector (Fin.castAdd k))))
    (fun j => ContinuousLinearMap.proj (Fin.natAdd n j)))

@[simp] theorem ordinaryBlockLinear_left {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {n k : ℕ} (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (x : Fin (n + k) → 𝕜) (i : Fin n) :
    ordinaryBlockLinear k L x (Fin.castAdd k i) = L (fun j => x (Fin.castAdd k j)) i := by
  simp [ordinaryBlockLinear, coordinateSelector]

@[simp] theorem ordinaryBlockLinear_right {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {n k : ℕ} (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (x : Fin (n + k) → 𝕜) (j : Fin k) :
    ordinaryBlockLinear k L x (Fin.natAdd n j) = x (Fin.natAdd n j) := by
  simp [ordinaryBlockLinear, coordinateSelector]

@[simp] theorem ordinaryBlockLinear_id {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {n k : ℕ} : ordinaryBlockLinear k (ContinuousLinearMap.id 𝕜 (Fin n → 𝕜)) =
      ContinuousLinearMap.id 𝕜 (Fin (n + k) → 𝕜) := by
  ext x i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp

/-- The original ordinary point is b and the new point is c. -/
def affineOrdinaryMap {n : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (t : Space n) : Space n := b - L c + L t

@[simp] theorem affineOrdinaryMap_base {n : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) : affineOrdinaryMap b c L c = b := by
  simp [affineOrdinaryMap]

theorem affineOrdinaryMap_analytic {n : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (t : Space n) :
    AnalyticAt ℝ (affineOrdinaryMap b c L) t :=
  analyticAt_const.add (L.toContinuousLinearMap.analyticAt t)

/-- An affine ordinary change leaves every free input fixed. -/
def affinePacketInput {n : ℕ} (k : ℕ) (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (x : Space (n + k)) : Space (n + k) :=
  Fin.append (b - L c) 0 + ordinaryBlockLinear k L.toContinuousLinearMap x

/-- The same affine change on independent complex inputs. -/
def complexAffinePacketInput {n : ℕ} (k : ℕ) (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (z : ComplexSpace (n + k)) : ComplexSpace (n + k) :=
  Fin.append (fun i => ((b - L c) i : ℂ)) 0 +
    ordinaryBlockLinear k (complexOrdinaryLinear L.toContinuousLinearMap) z

@[simp] theorem affinePacketInput_free {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (x : Space (n + k)) (j : Fin k) :
    affinePacketInput k b c L x (Fin.natAdd n j) = x (Fin.natAdd n j) := by
  simp [affinePacketInput]

@[simp] theorem affinePacketInput_ordinary {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (x : Space (n + k)) (i : Fin n) :
    affinePacketInput k b c L x (Fin.castAdd k i) =
      affineOrdinaryMap b c L (fun j => x (Fin.castAdd k j)) i := by
  simp [affinePacketInput, affineOrdinaryMap]

/-- Both representative pullbacks use the same real affine change. -/
theorem complexAffinePacketInput_real {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (x : Space (n + k)) :
    complexAffinePacketInput k b c L (fun j => (x j : ℂ)) =
      fun j => (affinePacketInput k b c L x j : ℂ) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [complexAffinePacketInput, Pi.add_apply, Fin.append_left,
      ordinaryBlockLinear_left, affinePacketInput_ordinary, affineOrdinaryMap]
    rw [complexOrdinaryLinear_real]
    simp
  · simp [complexAffinePacketInput]

theorem affinePacketInput_analytic {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) : AnalyticOnNhd ℝ (affinePacketInput k b c L) univ :=
  fun x _ => analyticAt_const.add ((ordinaryBlockLinear k L.toContinuousLinearMap).analyticAt x)

theorem complexAffinePacketInput_smooth {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) : ContDiff ℝ ⊤ (complexAffinePacketInput k b c L) :=
  contDiff_const.add
    ((ordinaryBlockLinear k (complexOrdinaryLinear L.toContinuousLinearMap)).restrictScalars ℝ).contDiff

@[simp] theorem affineOrdinaryMap_identity {n : ℕ} (b : Space n) :
    affineOrdinaryMap b b (ContinuousLinearEquiv.refl ℝ (Space n)) = id := by
  funext t
  simp [affineOrdinaryMap]

@[simp] theorem affinePacketInput_identity {n k : ℕ} (b : Space n) :
    affinePacketInput k b b (ContinuousLinearEquiv.refl ℝ (Space n)) = id := by
  funext x i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
    simp [affinePacketInput]

@[simp] theorem complexAffinePacketInput_identity {n k : ℕ} (b : Space n) :
    complexAffinePacketInput k b b (ContinuousLinearEquiv.refl ℝ (Space n)) = id := by
  funext z i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
    simp [complexAffinePacketInput]

/-- Smooth pullback keeps the actual representative and its original tag,
with the full inverse-image domain. -/
def LiftedFunction.smoothPullback {Tag : Type} {d e : ℕ}
    (A : ComplexSpace e → ComplexSpace d) (hA : ContDiff ℝ ⊤ A)
    (f : LiftedFunction Tag d) : LiftedFunction Tag e where
  Representative := f.Representative
  tag := f.tag
  domain := fun r => A ⁻¹' f.domain r
  domain_open := fun r => (f.domain_open r).preimage hA.continuous
  value := fun r x => f.value r (A x)
  smooth := fun r => (f.smooth r).comp (hA.of_le le_top).contDiffOn (fun _ hx => hx)
  overlap := fun _ _ h _ hx => f.overlap _ _ h hx

@[simp] theorem LiftedFunction.smoothPullback_identity {Tag : Type} {d : ℕ}
    (h : ContDiff ℝ ⊤ (id : ComplexSpace d → ComplexSpace d))
    (f : LiftedFunction Tag d) : f.smoothPullback id h = f := by
  cases f
  rfl

/-- Literal full-atlas transport under a general invertible affine ordinary
change, retaining both the original data regime and every separately chosen
regime. Source: 04-calculus.tex:95–109,210–241,1089–1144;
05-elimination.tex:710–718. -/
def AffineOrdinaryPacketTransport {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (c : Space n)
    (L : Space n ≃L[ℝ] Space n) (Q : RealPacketField Tag F n c) : Prop :=
  let input := affinePacketInput k b c L
  let pull := fun f : LiftedFunction Tag (n + k) =>
    f.smoothPullback (complexAffinePacketInput k b c L) (complexAffinePacketInput_smooth b c L)
  let germ := ComplexOrdinaryGerm.pullback (affineOrdinaryMap b c L)
    (affineOrdinaryMap_analytic b c L c) (affineOrdinaryMap_base b c L)
  Q.core.freeDomain = P.core.freeDomain ∧
  Q.core.ordinaryDomain = affineOrdinaryMap b c L ⁻¹' P.core.ordinaryDomain ∧
  (∀ x, x ∈ Q.core.realDomain ↔ input x ∈ P.core.realDomain) ∧
  (∀ x ∈ Q.core.realDomain, Q.value x = P.value (input x)) ∧
  Q.core.central = pull P.core.central ∧
  (∀ sign α, Q.core.raw sign α = pull (P.core.raw sign α)) ∧
  (∀ sign j l, Q.core.background sign j l = pull (P.core.background sign j l)) ∧
  (∀ sign j l, Q.core.logarithm sign j l = pull (P.core.logarithm sign j l)) ∧
  (∀ l sign α, (Q.core.backgroundAtlas l).raw sign α =
    pull ((P.core.backgroundAtlas l).raw sign α)) ∧
  (∀ sign ν, (Q.core.tree.array sign).coeff ν = germ ((P.core.tree.array sign).coeff ν)) ∧
  (∀ l sign ν, ((Q.core.backgroundAtlas l).tree.array sign).coeff ν =
    germ (((P.core.backgroundAtlas l).tree.array sign).coeff ν)) ∧
  (∀ x ∈ Q.core.realDomain, Q.core.realLift x = P.core.realLift (input x)) ∧
  (∀ x ∈ Q.core.realDomain, Q.scale x = P.scale (input x)) ∧
  (∀ a, input (Q.data.regime.point a) = P.data.regime.point a) ∧
  (∀ A : PacketRegimeWitness P.core, ∃ B : PacketRegimeWitness Q.core,
    ∀ a, input (B.point a) = A.point a) ∧
  Q.core.PrimitiveLift = P.core.PrimitiveLift ∧
  (∀ t, HEq (Q.core.primitiveLift t) (P.core.primitiveLift t)) ∧
  (∀ sign j α, Q.core.tree.children sign j α = P.core.tree.children sign j α) ∧
  (∀ l sign j α, (Q.core.backgroundAtlas l).tree.children sign j α =
    (P.core.backgroundAtlas l).tree.children sign j α) ∧
  (∃ cutoff : Q.core.Cutoff ≃ P.core.Cutoff, ∀ r,
    Q.core.cutoff r = pull (P.core.cutoff (cutoff r))) ∧
  (P.Positive ↔ Q.Positive) ∧
  (∀ limit : OrdinaryPacketLimit P, ∃ target : OrdinaryPacketLimit Q,
    target.value = fun t => limit.value (affineOrdinaryMap b c L t)) ∧
  ∀ h : Q.path_supply.History, ∃ g : P.path_supply.History,
    ((Q.path_supply.state h).family.test ()).path = ((P.path_supply.state g).family.test ()).path ∧
    (∀ z, complexAffinePacketInput k b c L (((Q.path_supply.state h).family.test ()).input z) =
      ((P.path_supply.state g).family.test ()).input z) ∧
    (∀ sign j, ((Q.path_supply.state h).evaluation ()).lift sign j =
      ((P.path_supply.state g).evaluation ()).lift sign j)

private theorem affine_germ_identity {n : ℕ} (b : Space n)
    (f : ComplexOrdinaryGerm b) :
    ComplexOrdinaryGerm.pullback (id : Space n → Space n) analyticAt_id rfl f = f := by
  apply Subtype.ext
  rcases f.property with ⟨g, hg, _⟩
  change f.val.compTendsto id tendsto_id = f.val
  rw [← hg]
  rfl

/-- Identity changes realize every clause of the full transport predicate
on any actual packet, with all its original histories and limit data. -/
theorem affine_ordinary_packet_transport_identity {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) :
    AffineOrdinaryPacketTransport P b (ContinuousLinearEquiv.refl ℝ (Space n)) P := by
  dsimp only [AffineOrdinaryPacketTransport]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun A => ⟨A, ?_⟩, rfl, fun _ => HEq.rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, ⟨Equiv.refl _, ?_⟩, Iff.rfl,
    fun limit => ⟨limit, ?_⟩, fun h => ⟨h, rfl, ?_, fun _ _ => rfl⟩⟩
  all_goals intros; simp only [affinePacketInput_identity, complexAffinePacketInput_identity,
    affineOrdinaryMap_identity, LiftedFunction.smoothPullback_identity,
    affine_germ_identity, Set.preimage_id]
  all_goals first | rfl | exact (affine_germ_identity b _).symm

/-- The independent affine change supplies the actual chart map needed by
ordinary derivative-coordinate constructions. -/
def AffineOrdinaryPacketTransport.toRealPacketMap {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b c : Space n} {P : RealPacketField Tag F n b}
    {L : Space n ≃L[ℝ] Space n} {Q : RealPacketField Tag F n c}
    (H : AffineOrdinaryPacketTransport P c L Q) : RealPacketMap P Q where
  map := affinePacketInput k b c L
  analytic := fun x _ => affinePacketInput_analytic b c L x (mem_univ _)
  admissible := fun x hx => H.2.2.1 x |>.mp hx
  actual_pullback := H.2.2.2.1
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := Function.Embedding.refl _
  free_node := fun _ => rfl
  free_input := fun x _ j => affinePacketInput_free b c L x j
  current_scale := by
    rcases H with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hscale, _⟩
    exact fun x hx i => congrFun (hscale x hx) i

#print axioms complexOrdinaryLinear_real
#print axioms complexAffinePacketInput_real
#print axioms affine_ordinary_packet_transport_identity
#print axioms AffineOrdinaryPacketTransport.toRealPacketMap

end Hilbert16.Blueprint
