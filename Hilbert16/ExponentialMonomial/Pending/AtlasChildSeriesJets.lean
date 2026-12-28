import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.BackgroundRoomRealization
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.SourceChildEvaluations
/-! # Exact weighted jets of finite atlas-child series -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

private theorem atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.flatMap_cons]
    rw [← PacketFormula.sum, ih]

private def backgroundChildTerm {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (l : Fin m) (sign : Bool) (j : Fin m) (t : ℝ) :
    PacketFormula C :=
  PacketFormula.mul
    (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(t : ℂ)))
      (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
    (PacketFormula.atom (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 t)))

private theorem backgroundTransition_eq_childSum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    PacketFormula.backgroundTransition l sign j terms =
      PacketFormula.sub (PacketFormula.atom (PacketAtom.background sign j l))
        (PacketFormula.sum (terms.map (backgroundChildTerm (C := C) l sign j))) := rfl

private theorem mem_atoms_backgroundChild {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) {a : ℝ} (ha : a ∈ terms) :
    (PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j 0 a)) ∈
      (PacketFormula.backgroundTransition l sign j terms).atoms := by
  rw [backgroundTransition_eq_childSum]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms, List.nil_append]
  rw [atoms_sum]
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩)
  simp [backgroundChildTerm, PacketFormula.atoms]

private theorem mem_atlasFactor {m : ℕ} (l : Fin m) {d : ℕ} (α : Space d)
    {children : Finset ℝ} {a : ℝ} (ha : a ∈ children) :
    (l, Fin.snoc α a) ∈ termFactors (atlasChildTerms l α children) := by
  have hτ : TaylorTerm.factor l (Fin.snoc α a) ∈ atlasChildTerms l α children := by
    rw [atlasChildTerms, atlasChildSeries, List.map_map]
    refine List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, ?_⟩
    simp
  exact mem_termFactors hτ (by simp [TaylorTerm.factor])

private theorem childLabel_eq {m : ℕ} (j : Fin m) (hnext : j.val + 1 < m) (a : ℝ) :
    (⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc,
        Fin.snoc (0 : Space j.val) a⟩ : PacketLabel m) =
      PacketLabel.child j (0 : Space j.val) a := by
  refine Sigma.ext ?_ ?_
  · exact Fin.ext rfl
  · exact HEq.rfl

private theorem atlasChildSeries_value_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {j : Fin m} (hn : j.val + 1 < m) (l : Fin m)
    {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hn⟩ terms) (s : CurrentRoom C sign j)
    (children : Finset ℝ) (x : ComplexSpace (n + k)) :
    TaylorSeries.value (S.valuation x) (s.scaleValue j x)
        (atlasChildSeries l (0 : Space j.val) children) =
      ∑ a ∈ children, Complex.exp (-(a : ℂ) * s.scaleValue j x) *
        (S.valuation x).factor (l, Fin.snoc (0 : Space j.val) a) := by
  unfold TaylorSeries.value atlasChildSeries TaylorSeries.weight
  rw [List.map_map, ← Finset.sum_map_toList]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro a _
  simp only [Function.comp_apply]
  congr 1
  simp [TaylorTerm.factor, TaylorTerm.value]

/-- Every sub-series uses the complete room's actual factor representatives.
Unfold its finite series value; all factors are present by hJ. Use the actual
transition's child domains, matching lifts and evaluation-to-representative
jet transport. The finite sum and product jet rules yield the ordered splits;
transitionWeightJet_eq_complexIndependentJet supplies the current weight.
Source: 04-calculus.tex:101–109,141–158,291–308,356–367. -/
theorem atlasChildSeries_jet_eq_weighted_children {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ) (H : RateThreshold m) (K : ℝ)
    (P : UniformBackgroundTransition A E l sign j M H K)
    (idx : ι) (hnext : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (A.test idx).admittedRegion H sign j .fringe)
    (s : CurrentRoom C sign j)
    (hs : s.lift = (E idx).lift sign j) (hxs : (A.test idx).input z ∈ s.domain)
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
      (atlasChildTerms l (0 : Space j.val) P.truncation.terms))
    (hS : S.room.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩)
    (hxS : (A.test idx).input z ∈ S.domain)
    (J : Finset ℝ) (hJ : J ⊆ P.truncation.terms) :
    ∀ word : List (ComplexDerivativeSlot (n + k)),
      complexIndependentJet word (fun x =>
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l (0 : Space j.val) J)) ((A.test idx).input z) =
        ∑ a ∈ J, ((wordSplits word).map fun qp =>
          transitionWeightJet (E idx) sign j a qp.1 z *
            ((E idx).backgroundRaw l sign (PacketLabel.child j 0 a)).jet qp.2 z).sum := by
  intro word
  let x0 := (A.test idx).input z
  let U : Set (ComplexSpace (n + k)) := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hx0 : x0 ∈ U := ⟨hxs, hxS⟩
  have hzDom : z ∈ ((A.test idx).geometry.room sign j).domain := hz.1.1
  let F : ℝ → ComplexSpace (n + k) → ℂ := fun a y =>
    Complex.exp (-(a : ℂ) * s.scaleValue j y) *
      (S.valuation y).factor (l, Fin.snoc (0 : Space j.val) a)
  have hvalue : (fun y => TaylorSeries.value (S.valuation y) (s.scaleValue j y)
      (atlasChildSeries l (0 : Space j.val) J)) = fun y => ∑ a ∈ J, F a y := by
    funext y
    simpa [F] using atlasChildSeries_value_eq hnext l S s J y
  rw [hvalue]
  have hdiff : ∀ a ∈ J, ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u (F a)) y := by
    intro a ha u y hy
    have hmem := mem_atlasFactor l (0 : Space j.val) (hJ ha)
    have hEq : F a = fun t =>
        Complex.exp (-(a : ℂ) * s.scaleValue j t) *
          S.factorValue t ⟨(l, Fin.snoc (0 : Space j.val) a), hmem⟩ := by
      funext t
      simp [F, TaylorRoom.valuation, TaylorRoom.factorValue, dite_eq_left hmem]
    rw [hEq]
    have hW : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun t => Complex.exp (-(a : ℂ) * s.scaleValue j t)) U :=
      (contDiffOn_const.mul ((s.scale_smooth j).mono Set.inter_subset_left)).cexp
    have hFac : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun t => S.factorValue t ⟨(l, Fin.snoc (0 : Space j.val) a), hmem⟩) U :=
      (S.factorValue_smooth _).mono Set.inter_subset_right
    exact smooth_jets_differentiable _ U hU (hW.mul hFac) u y hy
  rw [complexIndependentJet_finsum J F U hU hdiff word x0 hx0]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hmem := mem_atlasFactor l (0 : Space j.val) (hJ ha)
  have hEq : F a = fun t =>
      Complex.exp (-(a : ℂ) * s.scaleValue j t) *
        S.factorValue t ⟨(l, Fin.snoc (0 : Space j.val) a), hmem⟩ := by
    funext t
    simp [F, TaylorRoom.valuation, TaylorRoom.factorValue, dite_eq_left hmem]
  rw [hEq]
  have hWsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t => Complex.exp (-(a : ℂ) * s.scaleValue j t)) U :=
    (contDiffOn_const.mul ((s.scale_smooth j).mono Set.inter_subset_left)).cexp
  have hFsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t => S.factorValue t ⟨(l, Fin.snoc (0 : Space j.val) a), hmem⟩) U :=
    (S.factorValue_smooth _).mono Set.inter_subset_right
  rw [complexIndependentJet_mul_all_explicit word
    (fun t => Complex.exp (-(a : ℂ) * s.scaleValue j t))
    (fun t => S.factorValue t ⟨(l, Fin.snoc (0 : Space j.val) a), hmem⟩)
    U hU (smooth_jets_differentiable _ U hU hWsm)
    (smooth_jets_differentiable _ U hU hFsm) x0 hx0]
  refine list_sum_congr (wordSplits word) _ _ fun qp _ => ?_
  rw [transitionWeightJet_eq_complexIndependentJet (E idx) sign j a qp.1 hzDom s hxs hs]
  have hlab := childLabel_eq j hnext a
  have hzChild : z ∈ (E idx).backgroundRawDomain l sign
      (PacketLabel.child j (0 : Space j.val) a) :=
    (P.evaluation idx).atom_domains _
      (mem_atoms_backgroundChild l sign j P.truncation.terms.toList
        (Finset.mem_toList.mpr (hJ ha))) hz
  have hzf : z ∈ (E idx).backgroundRawDomain l sign
      ⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, Fin.snoc (0 : Space j.val) a⟩ :=
    hlab.symm ▸ hzChild
  rw [TaylorRoom.factor_jet_at (E idx) S hS hxS
    ⟨(l, Fin.snoc (0 : Space j.val) a), hmem⟩ hzf qp.2, hlab]

end Hilbert16.ExponentialMonomial
