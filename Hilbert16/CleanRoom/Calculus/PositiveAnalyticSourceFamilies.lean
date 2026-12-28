import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # Sources of an output raw from finite families of member sources

The members' prefixes which the output reads are demanded by the source request: where a raw
label of the output is demanded by a smaller request on the weakened test, the members' zero
prefix and the letters of its completed words are demanded by the larger request on the test, at
the same occurrence. The source decomposition of an output raw needs of the members only finite
families of supported sources whose sums are the members' defects on the output's paid region.
Source: `03-separation.tex:91–147,174–205`, `04-calculus.tex:95–127,407–452,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Demands of the source request -/

section Demands

variable {R O : PacketRequest m n k b} (hsrc : (sourceRequest A R).Refines O)
  (h : R.Refines O) {T : PacketTest F n b O}

include hsrc in
/-- **The members' prefixes are demanded.** Where the smaller request demands a raw label of the
output on the weakened test, the larger request demands every member prefix it reads on the test. -/
theorem sourceRequest_mainDemandAt {sign : Bool} {d : Fin (m + 1)} {α : Space d.val} {z : ℂ}
    (hd : (T.weaken h).MainDemandAt R sign ⟨d, α⟩ z) {β : Space d.val}
    (hβ : β ∈ sourcePrefixes A sign d α) : T.MainDemandAt O sign ⟨d, β⟩ z := by
  classical
  rcases PacketTest.mainDemandAt_mono (T := T) (T.ownerRegion_weaken_subset h) hd with
    ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hb, hs, hlab, hown, hz⟩
  · cases hα
    refine Or.inl ⟨j, β, rfl, hsrc.1 ?_, hz⟩
    show _ ∈ R.labels ∪ sourceLabels A R
    refine Finset.mem_union_right _ ?_
    unfold sourceLabels
    exact Finset.mem_biUnion.mpr ⟨_, hl, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
  · rcases v with ⟨vs, vl, vb, vo, vr⟩
    change vb = none at hb
    change vs = sign at hs
    change vl = ⟨d, α⟩ at hlab
    subst hb hlab hs
    have hmem : (⟨vs, ⟨d, β⟩, none, vo, vr⟩ : PacketDomainUse m) ∈
        (sourceRequest A R).domainUses := by
      show _ ∈ R.domainUses ++ sourceDomainUses A R.domainUses
      refine List.mem_append_right _ ?_
      unfold sourceDomainUses
      exact List.mem_flatMap.mpr ⟨_, hv, List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩⟩
    exact Or.inr ⟨_, hsrc.2.2.2.1 _ hmem, rfl, rfl, rfl, hown, hz⟩

include hsrc in
/-- The output's paid region on the weakened test lies in the members' paid regions of their
prefixes on the test. -/
theorem sourceRegion_member {C' : PacketCore Tag F n b} {H₀ H₁ : RateThreshold m}
    (hready : ∀ u, H₁.Ready T.path u → H₀.Ready T.path u) {sign : Bool} {j : Fin m}
    {α : Space j.val} {β : Space j.castSucc.val} (hβ : β ∈ sourcePrefixes A sign j.castSucc α)
    {z : ℂ} (hz : z ∈ (T.weaken h).sourceRegion H₁ sign j
      (PacketAtom.raw sign ⟨j.castSucc, α⟩ : PacketAtom C')) :
    z ∈ T.sourceRegion H₀ sign j (PacketAtom.raw sign ⟨j.castSucc, β⟩ : PacketAtom C') :=
  ⟨admittedRegion_weaken h hready sign j .band hz.1, sourceRequest_mainDemandAt hsrc h hz.2 hβ⟩

end Demands

/-! ## The source decomposition from families of member sources -/

section Decomposition

variable (H : RegularOperation A B) (rm : Room A H.domain) {Rq : PacketRequest m n k b}
  (T : PacketTest F n b Rq) (E : PacketEvaluation C T)
  (members : ∀ i, PacketEvaluation (A.core i) T) (window : RateThreshold m)
  (ready : ∀ᶠ u in atTop, window.Ready T.path u)
  (covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt Rq sign α z →
    z ∈ outputDomain H T E members sign α)

/-- **The sources of the defect of an output raw, from families of member sources.** As
`raw_sourceDecomposition`, with the members' defects at the sub-words given on the output's paid
region as finite sums of supported sources. -/
theorem raw_sourceDecomposition_families (sign : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k))
    (Hth : RateThreshold m)
    (hL : ∀ i (ν : Space j.castSucc.val), ((members i).raw sign ⟨j.castSucc, ν⟩).lift =
      ((evaluation H rm T E members window ready covers).raw sign ⟨j.castSucc, α⟩).lift)
    (hpt : ∀ z ∈ T.sourceRegion Hth sign j
        (PacketAtom.raw sign ⟨j.castSucc, α⟩ : PacketAtom (core H rm)),
      DefectPoint H rm (evaluation H rm T E members window ready covers) members sign
        j.castSucc α z)
    (c₀ : Fin s → Fin (wordSplits w).length → ℕ)
    (s₀ : ∀ i t, Fin (c₀ i t) → PacketSource (members i) sign j Hth)
    (h₀ : ∀ z ∈ T.sourceRegion Hth sign j
        (PacketAtom.raw sign ⟨j.castSucc, α⟩ : PacketAtom (core H rm)), ∀ i t,
      liftedDefect ((members i).raw sign ⟨j.castSucc, 0⟩) ((wordSplits w)[t.1]'t.2).2 dir z =
        ∑ r, (s₀ i t r).value z)
    (c₁ : ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc α), Fin p.1.val.length →
      Fin (wordSplits w).length → ℕ)
    (s₁ : ∀ p q t, Fin (c₁ p q t) → PacketSource (members (p.2.val q)) sign j Hth)
    (h₁ : ∀ z ∈ T.sourceRegion Hth sign j
        (PacketAtom.raw sign ⟨j.castSucc, α⟩ : PacketAtom (core H rm)), ∀ p q t,
      liftedDefect ((members (p.2.val q)).raw sign
          ⟨j.castSucc, exponentCoordinates j.castSucc.val (p.1.val.get q)⟩)
        ((wordSplits w)[t.1]'t.2).2 dir z = ∑ r, (s₁ p q t r).value z)
    (hroot : j.val = 0 → (∀ i t, c₀ i t = 0) ∧ ∀ p q t, c₁ p q t = 0)
    (lam c : ℝ) (hlam : 0 < lam)
    (hcoef₀ : ∀ p i t (r : Fin (c₀ i t)), ∀ z ∈ (T.geometry.room sign j).domain,
      Hth.Ready T.path z.re → (s₀ i t r).value z ≠ 0 →
      logPlusNorm (outputCoefZero H rm (evaluation H rm T E members window ready covers) members
          sign j.castSucc α hL w p i t z) ≤
        (1 - lam) * (s₀ i t r).precision * (s₀ i t r).cost z + c)
    (hcoef₁ : ∀ p q t (r : Fin (c₁ p q t)), ∀ z ∈ (T.geometry.room sign j).domain,
      Hth.Ready T.path z.re → (s₁ p q t r).value z ≠ 0 →
      logPlusNorm (outputCoefFactor H rm (evaluation H rm T E members window ready covers)
          members sign j.castSucc α hL w p q t z) ≤
        (1 - lam) * (s₁ p q t r).precision * (s₁ p q t r).cost z + c) :
    ∃ D : SourceDecomposition (evaluation H rm T E members window ready covers) sign j
        (.raw sign ⟨j.castSucc, α⟩) w dir Hth,
      D.count = ∑ x : CompletedPrefixTaylorIndex A sign j.castSucc α × Fin s ×
          Fin (wordSplits w).length, c₀ x.2.1 x.2.2 +
        ∑ x : (Σ p : CompletedPrefixTaylorIndex A sign j.castSucc α,
          Fin p.1.val.length × Fin (wordSplits w).length), c₁ x.1 x.2.1 x.2.2 ∧
      ∀ q, ∃ (e : Fin s) (src : PacketSource (members e) sign j Hth) (f : ℂ → ℂ),
        ((∃ t r, HEq src (s₀ e t r)) ∨
          ∃ p q' t r, p.2.val q' = e ∧ HEq src (s₁ p q' t r)) ∧
        ∃ hf, D.source q = factorSource
          (memberSource H rm T E members window ready covers e src) f lam hlam c hf := by
  refine exists_sourceDecomposition_two
    (fun x : CompletedPrefixTaylorIndex A sign j.castSucc α × Fin s × Fin (wordSplits w).length =>
      c₀ x.2.1 x.2.2)
    (fun x : (Σ p : CompletedPrefixTaylorIndex A sign j.castSucc α,
        Fin p.1.val.length × Fin (wordSplits w).length) => c₁ x.1 x.2.1 x.2.2)
    (fun x r => factorSource (memberSource H rm T E members window ready covers x.2.1
        (s₀ x.2.1 x.2.2 r))
      (outputCoefZero H rm (evaluation H rm T E members window ready covers) members sign
        j.castSucc α hL w x.1 x.2.1 x.2.2) lam hlam c (hcoef₀ x.1 x.2.1 x.2.2 r))
    (fun x r => factorSource (memberSource H rm T E members window ready covers (x.1.2.val x.2.1)
        (s₁ x.1 x.2.1 x.2.2 r))
      (outputCoefFactor H rm (evaluation H rm T E members window ready covers) members sign
        j.castSucc α hL w x.1 x.2.1 x.2.2) lam hlam c (hcoef₁ x.1 x.2.1 x.2.2 r))
    (fun z hz => (hpt z hz).1) ?_ ?_
    (fun S => ∃ (e : Fin s) (src : PacketSource (members e) sign j Hth) (f : ℂ → ℂ),
        ((∃ t r, HEq src (s₀ e t r)) ∨
          ∃ p q' t r, p.2.val q' = e ∧ HEq src (s₁ p q' t r)) ∧
        ∃ hf, S = factorSource
          (memberSource H rm T E members window ready covers e src) f lam hlam c hf) ?_ ?_
  · intro z hz
    have hp := hpt z hz
    have hinput : dir = .path → DifferentiableAt ℂ T.input z := fun _ =>
      (input_analyticAt_of_mem T hp.1.1.1.1 hp.1.1.1.2).differentiableAt
    refine (raw_defect_fin H rm (evaluation H rm T E members window ready covers) members sign
      j.castSucc α hL w dir hp hinput).trans ?_
    have e₀ := h₀ z hz
    have e₁ := h₁ z hz
    rw [Fintype.sum_sigma (α := fun p : CompletedPrefixTaylorIndex A sign j.castSucc α =>
      Fin p.1.val.length × Fin (wordSplits w).length)]
    simp only [e₀, e₁, Finset.mul_sum, Finset.sum_add_distrib, Fintype.sum_prod_type]
    rfl
  · intro hj
    obtain ⟨r₀, r₁⟩ := hroot hj
    exact ⟨fun x => r₀ x.2.1 x.2.2, fun x => r₁ x.1 x.2.1 x.2.2⟩
  · intro x r
    exact ⟨x.2.1, s₀ x.2.1 x.2.2 r, _, Or.inl ⟨x.2.2, r, HEq.rfl⟩, _, rfl⟩
  · intro x r
    exact ⟨x.1.2.val x.2.1, s₁ x.1 x.2.1 x.2.2 r, _,
      Or.inr ⟨x.1, x.2.1, x.2.2, r, rfl, HEq.rfl⟩, _, rfl⟩

end Decomposition

#print axioms sourceRequest_mainDemandAt
#print axioms sourceRegion_member
#print axioms raw_sourceDecomposition_families

end Hilbert16.CleanRoom.PositiveAnalytic
