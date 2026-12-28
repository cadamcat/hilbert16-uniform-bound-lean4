import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRawJets
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRawSources
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateTransition
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-! # Differentiated bounds of the coordinate leaf from base bounds -/
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
private def coordinateAtomMap (P : RealPacketField Tag F n b) (j : Fin n) : PacketAtom P.core → PacketAtom (coordinateCore P j)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign l l' => .background sign l l'
  | .logarithm sign l l' => .logarithm sign l l'
  | .cutoff c => .cutoff c
private def coordinateAtomUnmap (P : RealPacketField Tag F n b) (j : Fin n) : PacketAtom (coordinateCore P j) → PacketAtom P.core
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign l l' => .background sign l l'
  | .logarithm sign l l' => .logarithm sign l l'
  | .cutoff c => .cutoff c
private theorem coordinateAtomUnmap_map (P : RealPacketField Tag F n b) (j : Fin n) (a : PacketAtom P.core) : coordinateAtomUnmap P j (coordinateAtomMap P j a) = a := by cases a <;> rfl
private def coordinateFormulaMap (P : RealPacketField Tag F n b) (j : Fin n) : PacketFormula P.core → PacketFormula (coordinateCore P j)
  | .constant c => .constant c
  | .coordinate a => .coordinate a
  | .atom a => .atom (coordinateAtomMap P j a)
  | .add f g => .add (coordinateFormulaMap P j f) (coordinateFormulaMap P j g)
  | .mul f g => .mul (coordinateFormulaMap P j f) (coordinateFormulaMap P j g)
  | .inv f => .inv (coordinateFormulaMap P j f)
  | .exp f => .exp (coordinateFormulaMap P j f)
  | .differentiate a f => .differentiate a (coordinateFormulaMap P j f)
private theorem coordinateFormulaMap_atoms (P : RealPacketField Tag F n b) (j : Fin n) (f : PacketFormula P.core) : (coordinateFormulaMap P j f).atoms = f.atoms.map (coordinateAtomMap P j) := by induction f <;> simp [coordinateFormulaMap, PacketFormula.atoms, *]
private theorem coordinateFormulaMap_eval (P : RealPacketField Tag F n b) (j : Fin n) (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ) (f : PacketFormula P.core) : (coordinateFormulaMap P j f).eval (fun a x => v (coordinateAtomUnmap P j a) x) = f.eval v := by induction f <;> simp [coordinateFormulaMap, PacketFormula.eval, coordinateAtomUnmap_map, *]
private theorem coordinateFormulaMap_sum (P : RealPacketField Tag F n b) (j : Fin n) (fs : List (PacketFormula P.core)) : coordinateFormulaMap P j (PacketFormula.sum fs) = PacketFormula.sum (fs.map (coordinateFormulaMap P j)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => change PacketFormula.add (coordinateFormulaMap P j f) (coordinateFormulaMap P j (PacketFormula.sum fs)) = _; rw [ih]; rfl
private theorem coordinateAtoms_sum {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) : (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih => change (PacketFormula.add f (PacketFormula.sum fs)).atoms = f.atoms ++ fs.flatMap PacketFormula.atoms; simp [PacketFormula.atoms, ih]
private theorem coordinateFormulaMap_regular (P : RealPacketField Tag F n b) (j : Fin n) (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ) (f : PacketFormula P.core) : (coordinateFormulaMap P j f).RegularAt (fun a x => v (coordinateAtomUnmap P j a) x) = f.RegularAt v := by induction f <;> simp [coordinateFormulaMap, PacketFormula.RegularAt, coordinateFormulaMap_eval, coordinateAtomUnmap_map, *]
private theorem coordinateFormulaMap_normalization (P : RealPacketField Tag F n b) (j : Fin n) (sign : Bool) (l : Fin m) (ν : Space m) : coordinateFormulaMap P j (PacketFormula.normalization (C := P.core) sign l ν) = PacketFormula.normalization (C := coordinateCore P j) sign l ν := by simp only [PacketFormula.normalization]; change PacketFormula.exp (coordinateFormulaMap P j (PacketFormula.sum _)) = _; rw [coordinateFormulaMap_sum, List.map_ofFn]; rfl
private theorem coordinateFormulaMap_backgroundTransition (P : RealPacketField Tag F n b) (j : Fin n) (node : Fin m) (sign : Bool) (l : Fin m) (terms : List ℝ) : coordinateFormulaMap P j (PacketFormula.backgroundTransition (C := P.core) node sign l terms) = PacketFormula.backgroundTransition (C := coordinateCore P j) node sign l terms := by simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg]; change PacketFormula.add _ (PacketFormula.mul _ (coordinateFormulaMap P j (PacketFormula.sum _))) = _; rw [coordinateFormulaMap_sum, List.map_map]; rfl
private theorem coordinateFormulaMap_backgroundLabelTransition (P : RealPacketField Tag F n b) (j : Fin n) (node : Fin m) (sign : Bool) (l : Fin m) (α : Space l.val) (terms : List ℝ) : coordinateFormulaMap P j (PacketFormula.backgroundLabelTransition (C := P.core) node sign l α terms) = PacketFormula.backgroundLabelTransition (C := coordinateCore P j) node sign l α terms := by simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg]; change PacketFormula.add _ (PacketFormula.mul _ (coordinateFormulaMap P j (PacketFormula.sum _))) = _; rw [coordinateFormulaMap_sum, List.map_map]; rfl
private def coordinateIsRaw {C : PacketCore Tag F n b} : PacketAtom C → Prop
  | .raw _ _ => True
  | _ => False
private theorem coordinate_logPlusNorm_nonnegative (z : ℂ) : 0 ≤ logPlusNorm z := by unfold logPlusNorm; exact Real.log_nonneg (le_max_left 1 ‖z‖)
private theorem coordinateOverlayWordToBase {R O : PacketRequest m n k b}
    (hSO : (R.overlay O).Refines O) {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (R.overlay O).derivatives) : word ∈ O.derivatives := hSO.2.2.1 hw
private theorem coordinateAtomMap_domain_eq (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) (a : PacketAtom P.core) (ha : ¬ coordinateIsRaw a) : (coordinateAtomMap P j a).domain (coordinateOverlayEvaluation P j hPO E) = a.domain E := by
  let h := (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO))
  cases a with
  | background sign l i | logarithm sign l i =>
    change ((T.weaken h).geometry.room sign l).domain = (T.geometry.room sign l).domain
    rw [T.weaken_room_of_backstep h rfl]
  | _ => first | exact (ha trivial).elim | rfl
private def coordinateMechanismMap (P : RealPacketField Tag F n b) (j : Fin n) {l : Fin m} : SourceMechanism P.core l → SourceMechanism (coordinateCore P j) l
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join i hi => .join i hi
private theorem coordinateMechanismMap_joinIndex (P : RealPacketField Tag F n b) (j : Fin n) {l : Fin m} (μ : SourceMechanism P.core l) : (coordinateMechanismMap P j μ).joinIndex = μ.joinIndex := by cases μ <;> rfl
private theorem coordinateMechanismMap_eq_cutoff (P : RealPacketField Tag F n b) (j : Fin n) {l : Fin m} {μ : SourceMechanism P.core l} {c : P.core.Cutoff} {r : Fin m} {hr : r < l} {hd : r ∉ Set.range F.freeNode} {hl : ∀ v, v < l → F.coefficient r v = 0} {cos : Option (Fin m)} {hc : ∀ v, cos = some v → l ≤ v} (h : coordinateMechanismMap P j μ = .cutoff c r hr hd hl cos hc) : μ = .cutoff c r hr hd hl cos hc := by
  cases μ with
  | cutoff c' r' hr' hd' hl' cos' hc' => simp only [coordinateMechanismMap, SourceMechanism.cutoff.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | join v hv => simp [coordinateMechanismMap] at h
private theorem coordinateMechanismMap_baseline (P : RealPacketField Tag F n b) (j : Fin n) {l : Fin m} (μ : SourceMechanism P.core l) (sign : Bool) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {T : PacketTest F n b O} : (coordinateMechanismMap P j μ).baseline sign (T.weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO))) = μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i hi => rfl
private theorem coordinateMechanismMap_region (P : RealPacketField Tag F n b) (j : Fin n) {l : Fin m} (μ : SourceMechanism P.core l) (sign : Bool) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) : (coordinateMechanismMap P j μ).region (coordinateOverlayEvaluation P j hPO E) sign = μ.region E sign := by
  let h := (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO))
  cases μ with
  | join i _ =>
    change ((T.weaken h).geometry.room sign i).collar = (T.geometry.room sign i).collar
    rw [T.weaken_room_of_backstep h rfl]
  | cutoff => rfl
private def coordinateSourceMap (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι) {H₀ H₁ : RateThreshold m} (hReady : ∀ (path : FreePath F) (u : ℝ), H₁.Ready path u → H₀.Ready path u) {sign : Bool} {l : Fin m} (S : PacketSource (E i) sign l H₀) : PacketSource (coordinateOverlayEvaluation P j hPO (E i)) sign l H₁ := {
  mechanism := coordinateMechanismMap P j S.mechanism, value := S.value
  support := by rw [coordinateMechanismMap_region P j S.mechanism sign hPO (E i)]; exact S.support
  cost := S.cost, costLower := S.costLower, costLower_positive := S.costLower_positive
  cost_comparison := by intro z hz hr hv; rw [coordinateMechanismMap_baseline P j S.mechanism sign hPO]; exact S.cost_comparison z ((A.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) hz) (hReady _ z.re hr) hv
  cost_positive := by intro z hz hr hv; exact S.cost_positive z ((A.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) hz) (hReady _ z.re hr) hv
  prefactor := S.prefactor, prefactor_positive := S.prefactor_positive, precision := S.precision, precision_positive := S.precision_positive
  estimate := by intro z hz hr; exact S.estimate z ((A.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) hz) (hReady _ z.re hr)
}
private theorem coordinateAtomMap_defect_eq (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) (a : PacketAtom P.core) (ha : ¬ coordinateIsRaw a) (word : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) : liftedDefect ((coordinateAtomMap P j a).evaluation (coordinateOverlayEvaluation P j hPO E)) word dir = liftedDefect (a.evaluation E) word dir := by cases a <;> first | exact (ha trivial).elim | rfl
private def coordinateDecompositionMap (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι) {H₀ H₁ : RateThreshold m} (hReady : ∀ (path : FreePath F) (u : ℝ), H₁.Ready path u → H₀.Ready path u) {sign : Bool} {l : Fin m} {a : PacketAtom P.core} (ha : ¬ coordinateIsRaw a) {word : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)} (D : SourceDecomposition (E i) sign l a word dir H₀) : SourceDecomposition (coordinateOverlayEvaluation P j hPO (E i)) sign l (coordinateAtomMap P j a) word dir H₁ := by
  have ref := PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)
  have region :
      ((coordinateOverlayFamily hPO A).test i).sourceRegion H₁ sign l (coordinateAtomMap P j a) ⊆
        (A.test i).sourceRegion H₀ sign l a := by
    cases a <;> exact RequestBoundsRestriction.sourceRegion_refines
      (U := (coordinateOverlayFamily hPO A).test i) ref
      ((A.test i).ownerRegion_weaken_subset ref) le_rfl (hReady (A.test i).path)
  refine ⟨D.count, fun q => coordinateSourceMap P j hPO E i hReady (D.source q),
    ?_, ?_, D.root_count⟩
  · rw [coordinateAtomMap_domain_eq P j hPO (E i) a ha]
    exact region.trans D.atom_domain
  · intro z hz
    rw [coordinateAtomMap_defect_eq P j hPO (E i) a ha word dir]
    exact D.exact_sum z (region hz)
private def coordinateFormulaEvaluation (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) {f : PacketFormula P.core} {D : Set ℂ} (V : FormulaEvaluation E f D) (hf : ∀ a, a ∈ f.atoms → ¬ coordinateIsRaw a) : FormulaEvaluation (coordinateOverlayEvaluation P j hPO E) (coordinateFormulaMap P j f) D := by
  refine ⟨?_, V.jet, ?_⟩
  · intro a ha; rw [coordinateFormulaMap_atoms] at ha; rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩; rw [coordinateAtomMap_domain_eq P j hPO E a₀ (hf a₀ ha₀)]; exact V.atom_domains a₀ ha₀
  · intro z hz
    obtain ⟨W, v, hW, hzin, hreps, hregular, hjet⟩ := V.local_formula z hz; refine ⟨W, fun a x => v (coordinateAtomUnmap P j a) x, hW, hzin, ?_, ?_, ?_⟩
    · intro a ha
      rw [coordinateFormulaMap_atoms] at ha; rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      cases a₀ with
      | raw sign α => exact (hf _ ha₀ trivial).elim
      | backgroundRaw node sign α => exact hreps (.backgroundRaw node sign α) ha₀
      | background sign l l' => exact hreps (.background sign l l') ha₀
      | logarithm sign l l' => exact hreps (.logarithm sign l l') ha₀
      | cutoff c => exact hreps (.cutoff c) ha₀
    · intro x hx; rw [coordinateFormulaMap_regular]; exact hregular x hx
    · intro w; rw [coordinateFormulaMap_eval]; exact hjet w
private def coordinateBackgroundTransitionMap (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) {node : Fin m} {sign : Bool} {l : Fin m} {M : ℝ} {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ} (hReady : ∀ (path : FreePath F) (u : ℝ), H₁.Ready path u → H₀.Ready path u) (hK : K₀ ≤ K₁) (U : UniformBackgroundTransition A E node sign l M H₀ K₀) : UniformBackgroundTransition (coordinateOverlayFamily hPO A) (fun i => coordinateOverlayEvaluation P j hPO (E i)) node sign l M H₁ K₁ := by
  have ref := PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)
  have sub (i : ι) :
      ((coordinateOverlayFamily hPO A).test i).admittedRegion H₁ sign l .fringe ⊆
        (A.test i).admittedRegion H₀ sign l .fringe :=
    fun _ hz => ⟨(A.test i).weaken_fringe_subset ref hz.1, hz.2.1, hReady _ _ hz.2.2⟩
  refine ⟨U.truncation, U.cutoff_positive, U.truncation_terms, ?_, ?_, ?_⟩
  · intro i
    let x := (U.evaluation i).restrict (sub i)
    let y := coordinateFormulaEvaluation P j hPO (E i) x (by
      intro a ha
      cases a <;> simp [coordinateIsRaw, PacketFormula.backgroundTransition,
        PacketFormula.atoms, PacketFormula.sub, PacketFormula.neg, coordinateAtoms_sum] at ha ⊢)
    have jets : y.jet = x.jet := rfl
    exact ⟨by simpa only [coordinateFormulaMap_backgroundTransition, coordinateOverlayFamily, ControlledPacketTests.weaken, PacketTest.weaken] using! y.atom_domains,
      x.jet, by simpa only [jets, coordinateFormulaMap_backgroundTransition, coordinateOverlayFamily, ControlledPacketTests.weaken, PacketTest.weaken] using! y.local_formula⟩
  · intro i word hw z hz
    exact (U.estimate i word (coordinateOverlayWordToBase ref hw) z (sub i hz)).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
  · intro i next word hw z hz
    exact U.zero_child i next word (coordinateOverlayWordToBase ref hw) z (sub i hz)
private def coordinateBackgroundLabelTransitionMap (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) {node : Fin m} {sign : Bool} {l : Fin m} {α : Space l.val} {M : ℝ} {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ} (hReady : ∀ (path : FreePath F) (u : ℝ), H₁.Ready path u → H₀.Ready path u) (hK : K₀ ≤ K₁) (U : UniformBackgroundLabelTransition A E node sign l α M H₀ K₀) : UniformBackgroundLabelTransition (coordinateOverlayFamily hPO A) (fun i => coordinateOverlayEvaluation P j hPO (E i)) node sign l α M H₁ K₁ := by
  have ref := PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)
  have sub (i : ι) :
      ((coordinateOverlayFamily hPO A).test i).admittedRegion H₁ sign l .fringe ⊆
        (A.test i).admittedRegion H₀ sign l .fringe :=
    fun _ hz => ⟨(A.test i).weaken_fringe_subset ref hz.1, hz.2.1, hReady _ _ hz.2.2⟩
  refine ⟨U.truncation, U.truncation_terms, ?_, ?_⟩
  · intro i
    let x := (U.evaluation i).restrict (sub i)
    let y := coordinateFormulaEvaluation P j hPO (E i) x (by
      intro a ha
      cases a <;> simp [coordinateIsRaw, PacketFormula.backgroundLabelTransition,
        PacketFormula.atoms, PacketFormula.sub, PacketFormula.neg, coordinateAtoms_sum] at ha ⊢)
    have jets : y.jet = x.jet := rfl
    exact ⟨by simpa only [coordinateFormulaMap_backgroundLabelTransition, coordinateOverlayFamily, ControlledPacketTests.weaken, PacketTest.weaken] using! y.atom_domains,
      x.jet, by simpa only [jets, coordinateFormulaMap_backgroundLabelTransition, coordinateOverlayFamily, ControlledPacketTests.weaken, PacketTest.weaken] using! y.local_formula⟩
  · intro i word hw z hz
    exact (U.estimate i word (coordinateOverlayWordToBase ref hw) z (sub i hz)).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
private theorem coordinateSourceObjectToBase (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hSO : (R.overlay O).Refines O) {a : PacketAtom (coordinateCore P j)} {sign : Bool} {l : Fin m} (ha : RequestedSourceObject (R.overlay O) sign l a) : RequestedSourceObject O sign l (coordinateAtomUnmap P j a) := by
  rcases ha with ⟨α, rfl, hα⟩ | ⟨node, rfl⟩ | ⟨node, α, rfl, hα⟩
  · exact Or.inl ⟨α, rfl, RequestBoundsRestriction.requestedMainLabel_refines hSO hα⟩
  · exact Or.inr (Or.inl ⟨node, rfl⟩)
  · exact Or.inr (Or.inr ⟨node, α, rfl, RequestedBackgroundLabel.mono hSO hα⟩)
private noncomputable def coordinateRawDecompositionChoice (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι) (sign : Bool) (l : Fin m) (s : Bool) (α : PacketLabel m) (ha : RequestedSourceObject (C := coordinateCore P j) (R.overlay O) sign l (.raw s α)) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.overlay O).derivatives) (dir : DefectDirection (n + k)) (H : RateThreshold m)
    (cover : ∀ z : ℂ, (A.test i).InWindow H z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) : SourceDecomposition (coordinateOverlayEvaluation P j hPO (E i)) sign l (.raw s α) word dir H := Classical.choose (coordinateRaw_sourceDecomposition P j hPO (E i) sign l s α ha word dir H cover)
private theorem coordinateRawDecompositionChoice_count (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι) (sign : Bool) (l : Fin m) (s : Bool) (α : PacketLabel m) (ha : RequestedSourceObject (C := coordinateCore P j) (R.overlay O) sign l (.raw s α)) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.overlay O).derivatives) (dir : DefectDirection (n + k)) (H : RateThreshold m)
    (cover : ∀ z : ℂ, (A.test i).InWindow H z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) : (coordinateRawDecompositionChoice P j hPO E i sign l s α ha word hw dir H cover).count = 0 := Classical.choose_spec (coordinateRaw_sourceDecomposition P j hPO (E i) sign l s α ha word dir H cover)
private noncomputable def coordinateOutputSources (P : RealPacketField Tag F n b) (j : Fin n) {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O) (hSO : (R.overlay O).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (B : DifferentiatedPacketBounds A E) (H : RateThreshold m) (hReady : ∀ (path : FreePath F) (u : ℝ), H.Ready path u → B.threshold.Ready path u) (i : ι) (sign : Bool) (l : Fin m) (a : PacketAtom (coordinateCore P j)) (ha : RequestedSourceObject (R.overlay O) sign l a) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.overlay O).derivatives) (dir : DefectDirection (n + k)) : SourceDecomposition (coordinateOverlayEvaluation P j hPO (E i)) sign l a word dir H := by
  cases a with
  | raw s α =>
    exact coordinateRawDecompositionChoice P j hPO E i sign l s α ha word hw dir H
      (fun z hz => B.coverage i z ⟨hz.1, hReady _ _ hz.2⟩)
  | backgroundRaw node s α => have hbase := coordinateSourceObjectToBase P j hSO ha; have D := B.toUniformPacketBounds.sources i sign l (coordinateAtomUnmap P j (.backgroundRaw node s α)) hbase word (coordinateOverlayWordToBase hSO hw) dir; have D' := coordinateDecompositionMap P j hPO E i hReady (by simp [coordinateIsRaw, coordinateAtomUnmap]) D; exact D'
  | background s l' node => have hbase := coordinateSourceObjectToBase P j hSO ha; have D := B.toUniformPacketBounds.sources i sign l (coordinateAtomUnmap P j (.background s l' node)) hbase word (coordinateOverlayWordToBase hSO hw) dir; have D' := coordinateDecompositionMap P j hPO E i hReady (by simp [coordinateIsRaw, coordinateAtomUnmap]) D; exact D'
  | logarithm s l' node => exact False.elim (by simpa [RequestedSourceObject] using ha)
  | cutoff c => exact False.elim (by simpa [RequestedSourceObject] using ha)
/-- Differentiated bounds of the coordinate leaf retain the base sources,
normalizations, join reserves and safe columns. The coordinate raw jets are
bounded and have no defect sources. Fixed source data are chosen before every
numerical loss level; one fixed offset transports cutoff and later-join losses.
Source: 03-separation.tex:91–205; 04-calculus.tex:90–158,210–285,407–452. -/
/- Reuse the base/displayed threshold and the bounded coordinate jet estimate.
Copy non-raw decompositions with their actual cutoff rules, costs and precision.
Choose normalization data and join reserve once, then transport all ten source
loss fields at each positive epsilon using the base event with a fixed offset.
Retain both baseline thresholds, and use factor 1 with that same offset for
both pointwise cutoff factors and later-join factors. -/
theorem coordinate_boundsOfBase_numerical (P : RealPacketField Tag F n b) (j : Fin n) (ι : Type)
    (R O : PacketRequest m n k b) (hPO : (coordinatePrepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation P.core (A_base.test i))
    (B : DifferentiatedPacketBounds A_base E_base) :
    ∃ B' : DifferentiatedPacketBounds (coordinateOverlayFamily hPO A_base)
        (fun i => coordinateOverlayEvaluation P j hPO (E_base i)),
      PreparedBoundsOutput B B' ∧
      B'.joinPrecision = B.joinPrecision ∧
      B'.sourcePrecision = B.sourcePrecision ∧
      B'.joinWeight = B.joinWeight ∧
      B'.joinReserve = B.joinReserve ∧
      ∃ sourceIndex : PacketSourceIndex B'.toUniformPacketBounds →
          PacketSourceIndex B.toUniformPacketBounds,
        ∀ s, (sourceIndex s).member = s.member ∧
          (sourceIndex s).sign = s.sign ∧
          (sourceIndex s).band = s.band ∧
          (∀ z, s.term.cost z = (sourceIndex s).term.cost z) ∧
          s.term.precision = (sourceIndex s).term.precision ∧
          s.term.costLower = (sourceIndex s).term.costLower ∧
          s.term.mechanism.joinIndex = (sourceIndex s).term.mechanism.joinIndex ∧
          s.active ⊆ (sourceIndex s).active := by
  classical
  let S := R.overlay O; let hSO : S.Refines O := PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO); let A' := coordinateOverlayFamily hPO A_base; let E' := fun i => coordinateOverlayEvaluation P j hPO (E_base i); let Hd := Hilbert16.ExponentialMonomial.displayedGrowthThreshold A_base; let Hm : RateThreshold m := ⟨B.threshold.comparisons ++ Hd.comparisons⟩; let c := coordinateGrowthConst b j; let C₀ := max B.constant (c + 1); have hBconst : B.constant ≤ C₀ := le_max_left _ _; have hcconst : c + 1 ≤ C₀ := le_max_right _ _; have hC₀pos : 0 < C₀ := lt_of_lt_of_le B.constant_positive hBconst; have hC₀nn : 0 ≤ C₀ := hC₀pos.le; have hc1 : 1 ≤ |b j| + 3 := (by have := abs_nonneg (b j); linarith); have hc_nn : 0 ≤ c := (by change 0 ≤ Real.log (|b j| + 3); exact Real.log_nonneg hc1); have hReadyB (i : ι) (u : ℝ) (hr : Hm.Ready (A_base.test i).path u) : B.threshold.Ready (A_base.test i).path u := (by intro e he; exact hr e (List.mem_append.mpr (Or.inl he))); have hReadyD (i : ι) (u : ℝ) (hr : Hm.Ready (A_base.test i).path u) : Hd.Ready (A_base.test i).path u := (by intro e he; exact hr e (List.mem_append.mpr (Or.inr he))); have hReadyAny (path : FreePath F) (u : ℝ) (hr : Hm.Ready path u) : B.threshold.Ready path u := (by intro e he; exact hr e (List.mem_append.mpr (Or.inl he))); have hcScaled (x : ℝ) (hx : 1 ≤ x) : c ≤ C₀ * x := by
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    calc
      c ≤ c + 1 := by linarith
      _ = (c + 1) * 1 := by ring
      _ ≤ (c + 1) * x := mul_le_mul_of_nonneg_left hx (by linarith)
      _ ≤ C₀ * x := mul_le_mul_of_nonneg_right hcconst hx0
  have cover (i : ι) (z : ℂ) (hw : (A_base.test i).InWindow Hm z.re) :=
    B.coverage i z ⟨hw.1, hReadyB i _ hw.2⟩
  have rooms (i : ι) (sign : Bool) (l : Fin m) :
      (A'.test i).geometry.room sign l = (A_base.test i).geometry.room sign l :=
    (A_base.test i).weaken_room_of_backstep hSO rfl sign l
  have starts (i : ι) : (A'.test i).geometry.commonStart = (A_base.test i).geometry.commonStart :=
    (A_base.test i).weaken_commonStart_of_backstep hSO rfl
  have backgroundAt {i : ι} {node : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
      (hd : (A'.test i).BackgroundDemandAt S node sign α z) :
      (A_base.test i).BackgroundDemandAt O node sign α z :=
    RequestBoundsRestriction.backgroundDemandAt_refines hSO ((A_base.test i).ownerRegion_weaken_subset hSO) hd
  have hcoordLog (i : ι) (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (roomSign : Bool) (band : Fin m) (z : ℂ) (hz : z ∈ ((A_base.test i).geometry.room roomSign band).domain) : logPlusNorm (((E' i).raw sign α).jet word z) ≤ c := (by have hn := coordinateRawJet_norm_le P j hPO (E_base i) sign α word roomSign band z hz; change Real.log (max 1 ‖((E' i).raw sign α).jet word z‖) ≤ Real.log (|b j| + 3); apply Real.log_le_log (by positivity); exact max_le (by have := abs_nonneg (b j); linarith) (by linarith))
  have hReqBg {sign : Bool} {l : Fin m} {α : Space l.val} {node : Fin m} (h : RequestedBackgroundLabel S sign l α node) : RequestedBackgroundLabel O sign l α node := RequestedBackgroundLabel.mono hSO h
  have hRaw (i : ι) (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (roomSign : Bool) (band : Fin m) (z : ℂ) (hz : z ∈ ((A_base.test i).geometry.room roomSign band).belowSide) (hr : Hm.Ready (A_base.test i).path z.re) : logPlusNorm (((E' i).raw sign α).jet word z) ≤ C₀ * (((A_base.test i).geometry.determination roomSign band).scale band z).re := (hcoordLog i sign α word roomSign band z hz.1).trans (hcScaled _ (Hilbert16.ExponentialMonomial.displayedGrowth_point A_base i hz (hReadyD i z.re hr)).1)
  have ep (i : ι) : (A'.test i).path = (A_base.test i).path := rfl
  have hSafe (i : ι) (u : ℝ) (hs : SafeColumn (E_base i) B.threshold B.constant u) : SafeColumn (E' i) Hm C₀ u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign l α word _ z hz _ hr _
      replace hz := (A_base.test i).ownerRegion_weaken_subset hSO sign l .band hz
      exact hRaw i sign ⟨l.castSucc, α⟩ word sign l z hz hr.2
    · intro sign l hl α _ word _ z hcollar hzdom hr _ _
      replace hcollar := (A_base.test i).weaken_collar_subset hSO hcollar
      replace hzdom := (A_base.test i).weaken_domain_subset hSO hzdom
      exact hRaw i sign ⟨l.castSucc, α⟩ word sign l z (Hilbert16.ExponentialMonomial.entering_collar_belowSide (A_base.test i).geometry hl hcollar hzdom) hr.2
    · intro sign l α node hreq word hw z hz hzu hr demand
      replace hz := (A_base.test i).ownerRegion_weaken_subset hSO sign l .band hz
      have hreqO := hReqBg hreq
      have h := hs.background_growth sign l α node hreqO word (coordinateOverlayWordToBase hSO hw) z hz hzu ⟨hr.1, hReadyB i z.re hr.2⟩ (backgroundAt demand)
      have hscale := (A_base.test i).geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz)
      exact h.trans (mul_le_mul_of_nonneg_right hBconst hscale.le)
    · intro sign l hl α node hreq hEnter word hw z hcollar hzdom hr demand hwindow
      replace hcollar := (A_base.test i).weaken_collar_subset hSO hcollar
      replace hzdom := (A_base.test i).weaken_domain_subset hSO hzdom
      have hreqO := hReqBg hreq
      have hbelow := Hilbert16.ExponentialMonomial.entering_collar_belowSide (A_base.test i).geometry hl hcollar hzdom
      have h := hs.background_entering sign l hl α node hreqO hEnter word (coordinateOverlayWordToBase hSO hw) z hcollar hzdom ⟨hr.1, hReadyB i z.re hr.2⟩ (backgroundAt demand) hwindow
      have hscale := (A_base.test i).geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hbelow)
      exact h.trans (mul_le_mul_of_nonneg_right hBconst hscale.le)
  let src := coordinateOutputSources P j hPO hSO (A := A_base) E_base B Hm hReadyAny; let U : UniformPacketBounds A' E' := {
    constant := C₀, constant_positive := hC₀pos, threshold := Hm
    threshold_expressions := by
      intro e he; rcases List.mem_append.mp he with heB | heD
      · exact B.threshold_expressions e heB
      · exact Hilbert16.ExponentialMonomial.displayedGrowthThreshold_expressions A_base e heD
    coverage := fun i z hz => (cover i z hz).weaken hSO
    comparisons_diverge := by
      intro i e he; rcases List.mem_append.mp he with heB | heD
      · exact B.comparisons_diverge i e heB
      · obtain ⟨t, ht, hte⟩ :=
          Hilbert16.ExponentialMonomial.displayedGrowthThreshold_expressions A_base e heD
        rw [hte]; exact A_base.comparisons_diverge i t ht
    raw_growth := by intro i sign l α word _ z hz; have old := (A_base.test i).ownerRegion_weaken_subset hSO sign l .band hz.1.1; exact (hRaw i sign ⟨l.castSucc, α⟩ word sign l z old hz.1.2.2).trans (le_add_of_nonneg_right (mul_nonneg hC₀nn ((A_base.test i).path.enteringExceptional_nonnegative l)))
    side_growth := by intro i sign l α word _ z hz _; have old := (A_base.test i).weaken_fringe_subset hSO hz.1; exact hRaw i sign ⟨l.castSucc, α⟩ word sign l z (BandRoom.fringe_subset_belowSide _ old) hz.2.2
    background_raw_growth := by
      intro i sign l α node hreq word hw z hz hr demand; rw [rooms] at hz; have h := B.toUniformPacketBounds.background_raw_growth i sign l α node (hReqBg hreq) word (coordinateOverlayWordToBase hSO hw) z hz ⟨hr.1, hReadyB i z.re hr.2⟩ (backgroundAt demand); have hs := (A_base.test i).geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz); have he := (A_base.test i).path.enteringExceptional_nonnegative l
      calc
        logPlusNorm (((E' i).backgroundRaw node sign ⟨l.castSucc, α⟩).jet word z) ≤ B.constant * (((A_base.test i).geometry.determination sign l).scale l z).re + B.constant * (A_base.test i).path.enteringExceptional l := by
          exact h
        _ ≤ C₀ * (((A_base.test i).geometry.determination sign l).scale l z).re + C₀ * (A_base.test i).path.enteringExceptional l := by
          exact add_le_add (mul_le_mul_of_nonneg_right hBconst hs.le) (mul_le_mul_of_nonneg_right hBconst he)
    background_raw_side := by
      intro i sign l α node hreq word hw z hz hr demand; rw [rooms] at hz; have h := B.toUniformPacketBounds.background_raw_side i sign l α node (hReqBg hreq) word (coordinateOverlayWordToBase hSO hw) z hz ⟨hr.1, hReadyB i z.re hr.2⟩ (backgroundAt demand); have hs := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
      calc
        logPlusNorm (((E' i).backgroundRaw node sign ⟨l.castSucc, α⟩).jet word z) ≤ B.constant * (((A_base.test i).geometry.determination sign l).scale l z).re := by
          exact h
        _ ≤ C₀ * (((A_base.test i).geometry.determination sign l).scale l z).re := mul_le_mul_of_nonneg_right hBconst hs.le
    background_jets := by obtain ⟨Kbg, hbg⟩ := B.toUniformPacketBounds.background_jets; refine ⟨Kbg, ?_⟩; intro i sign l node word hw z hz hr; simp only [rooms i] at hz; exact hbg i sign l node word (coordinateOverlayWordToBase hSO hw) z hz (hReadyB i z.re hr)
    safe_columns := by intro i a ha hr; rw [starts i] at ha; obtain ⟨u, hu, hs⟩ := B.safe_columns i a ha (fun u hu => hReadyB i u (hr u hu)); exact ⟨u, hu, hSafe i u hs⟩
    transition := by intro t ht; have htR : t ∈ R.transitions := (by simpa [S, PacketRequest.overlay] using ht); exact (coordinate_uniformTransition P j hPO A_base E_base t htR Hm (K := C₀) hC₀nn cover).choose
    joinPrecision := B.toUniformPacketBounds.joinPrecision, joinPrecision_positive := B.toUniformPacketBounds.joinPrecision_positive, fringePrecision := B.toUniformPacketBounds.fringePrecision, fringePrecision_positive := B.toUniformPacketBounds.fringePrecision_positive
    background_join := by intro i sign l hl node z hz hr; simp only [rooms i] at hz; have h := B.toUniformPacketBounds.background_join i sign l hl node z hz (hReadyB i z.re hr); exact h.trans (mul_le_mul_of_nonneg_right hBconst (Real.exp_pos _).le)
    background_fringe := by intro i sign l hl node z hz hr; simp only [rooms i] at hz; have h := B.toUniformPacketBounds.background_fringe i sign l hl node z hz (hReadyB i z.re hr); exact h.trans (mul_le_mul_of_nonneg_right hBconst (Real.exp_pos _).le)
    sourceCount := B.toUniformPacketBounds.sourceCount, sourcePrecision := B.toUniformPacketBounds.sourcePrecision, sourcePrecision_positive := B.toUniformPacketBounds.sourcePrecision_positive, sources := src
    source_count := by
      intro i sg l a ha w hw d
      cases a with
      | raw sign α => change (coordinateRawDecompositionChoice P j hPO E_base i sg l sign α ha w hw d Hm (cover i)).count ≤ B.sourceCount; rw [coordinateRawDecompositionChoice_count]; exact Nat.zero_le _
      | backgroundRaw node sign α | background sign α node => exact B.source_count i sg l _ (coordinateSourceObjectToBase P j hSO ha) w (coordinateOverlayWordToBase hSO hw) d
      | logarithm sign band node => simp [RequestedSourceObject] at ha
      | cutoff c => simp [RequestedSourceObject] at ha
    source_precision := by
      intro i sg l a ha w hw d q
      cases a with
      | raw sign α => change Fin (coordinateRawDecompositionChoice P j hPO E_base i sg l sign α ha w hw d Hm (cover i)).count at q; exact Fin.elim0 (coordinateRawDecompositionChoice_count P j hPO E_base i sg l sign α ha w hw d Hm (cover i) ▸ q)
      | backgroundRaw node sign α | background sign α node => exact B.source_precision i sg l _ (coordinateSourceObjectToBase P j hSO ha) w (coordinateOverlayWordToBase hSO hw) d q
      | logarithm sign band node => simp [RequestedSourceObject] at ha
      | cutoff c => simp [RequestedSourceObject] at ha
    source_prefactor := by
      intro i sg l a ha w hw d q
      cases a with
      | raw sign α => change Fin (coordinateRawDecompositionChoice P j hPO E_base i sg l sign α ha w hw d Hm (cover i)).count at q; exact Fin.elim0 (coordinateRawDecompositionChoice_count P j hPO E_base i sg l sign α ha w hw d Hm (cover i) ▸ q)
      | backgroundRaw node sign α | background sign α node => exact (B.source_prefactor i sg l _ (coordinateSourceObjectToBase P j hSO ha) w (coordinateOverlayWordToBase hSO hw) d q).trans hBconst
      | logarithm sign band node => simp [RequestedSourceObject] at ha
      | cutoff c => simp [RequestedSourceObject] at ha
    source_cost_lower := by
      intro i sg l a ha w hw d q
      cases a with
      | raw sign α => change Fin (coordinateRawDecompositionChoice P j hPO E_base i sg l sign α ha w hw d Hm (cover i)).count at q; exact Fin.elim0 (coordinateRawDecompositionChoice_count P j hPO E_base i sg l sign α ha w hw d Hm (cover i) ▸ q)
      | backgroundRaw node sign α | background sign α node => exact B.source_cost_lower i sg l _ (coordinateSourceObjectToBase P j hSO ha) w (coordinateOverlayWordToBase hSO hw) d q
      | logarithm sign band node => simp [RequestedSourceObject] at ha
      | cutoff c => simp [RequestedSourceObject] at ha
  }
  let toBaseIndex (s' : PacketSourceIndex U) : PacketSourceIndex B.toUniformPacketBounds := {
    member := s'.member, sign := s'.sign, band := s'.band, atom := coordinateAtomUnmap P j s'.atom, requested := coordinateSourceObjectToBase P j hSO s'.requested, word := s'.word, word_requested := coordinateOverlayWordToBase hSO s'.word_requested, direction := s'.direction
    index := by
      rcases s' with ⟨i, sign, l, a, ha, word, hw, dir, q⟩
      cases a with
      | raw sg α => change Fin (coordinateRawDecompositionChoice P j hPO E_base i sign l sg α ha word hw dir Hm (cover i)).count at q; exact Fin.elim0 (coordinateRawDecompositionChoice_count P j hPO E_base i sign l sg α ha word hw dir Hm (cover i) ▸ q)
      | backgroundRaw node sg α | background sg α node => exact q
      | logarithm sg l' node => simp [RequestedSourceObject] at ha
      | cutoff c => simp [RequestedSourceObject] at ha
  }
  have pull (s' : PacketSourceIndex U) : (∀ z, s'.term.cost z = (toBaseIndex s').term.cost z) ∧ s'.term.precision = (toBaseIndex s').term.precision ∧ s'.term.costLower = (toBaseIndex s').term.costLower ∧ s'.term.mechanism.joinIndex = (toBaseIndex s').term.mechanism.joinIndex ∧ (∀ c, (∃ r hr hd hl cos hc, s'.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc) → ∃ r hr hd hl cos hc, (toBaseIndex s').term.mechanism = SourceMechanism.cutoff (C := P.core) c r hr hd hl cos hc) ∧ s'.active ⊆ (toBaseIndex s').active := by
    rcases s' with ⟨i, sign, l, a, ha, word, hw, dir, q⟩
    cases a with
    | raw sg α => change Fin (coordinateRawDecompositionChoice P j hPO E_base i sign l sg α ha word hw dir Hm (cover i)).count at q; exact Fin.elim0 (coordinateRawDecompositionChoice_count P j hPO E_base i sign l sg α ha word hw dir Hm (cover i) ▸ q)
    | backgroundRaw node sg α =>
      refine ⟨fun _ => rfl, rfl, rfl, ?_, ?_, ?_⟩
      · exact coordinateMechanismMap_joinIndex P j _
      · rintro c ⟨r, hr, hd, hl, cos, hc, h⟩; exact ⟨r, hr, hd, hl, cos, hc, coordinateMechanismMap_eq_cutoff P j h⟩
      · intro z hz
        exact ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hSO sign l .band hz.1.1.1, hz.1.1.2.1, hReadyAny _ _ hz.1.1.2.2⟩, backgroundAt hz.1.2⟩, hz.2⟩
    | background sg α node =>
      refine ⟨fun _ => rfl, rfl, rfl, ?_, ?_, ?_⟩
      · exact coordinateMechanismMap_joinIndex P j _
      · rintro c ⟨r, hr, hd, hl, cos, hc, h⟩; exact ⟨r, hr, hd, hl, cos, hc, coordinateMechanismMap_eq_cutoff P j h⟩
      · intro z hz
        exact ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hSO sign l .band hz.1.1.1, hz.1.1.2.1, hReadyAny _ _ hz.1.1.2.2⟩, trivial⟩, hz.2⟩
    | logarithm sg l' node => simp [RequestedSourceObject] at ha
    | cutoff c => simp [RequestedSourceObject] at ha
  have toBaseIndex_fields (s' : PacketSourceIndex U) : (toBaseIndex s').member = s'.member ∧ (toBaseIndex s').sign = s'.sign ∧ (toBaseIndex s').band = s'.band := ⟨rfl, rfl, rfl⟩; have cost_eq (s' : PacketSourceIndex U) (z : ℂ) : s'.term.cost z = (toBaseIndex s').term.cost z := (pull s').1 z; have precision_eq (s' : PacketSourceIndex U) : s'.term.precision = (toBaseIndex s').term.precision := (pull s').2.1; have lower_eq (s' : PacketSourceIndex U) : s'.term.costLower = (toBaseIndex s').term.costLower := (pull s').2.2.1; have toBaseIndex_joinIndex (s' : PacketSourceIndex U) : s'.term.mechanism.joinIndex = (toBaseIndex s').term.mechanism.joinIndex := (pull s').2.2.2.1; have toBaseIndex_cutoff (s' : PacketSourceIndex U) := (pull s').2.2.2.2.1; have activeOld (s' : PacketSourceIndex U) {z : ℂ} (hz : z ∈ s'.active) : z ∈ (toBaseIndex s').active := (pull s').2.2.2.2.2 hz; let norm' : ∀ i sign r, r ∈ S.normalizations → FormulaEvaluation (E' i) (PacketFormula.normalization sign r.band r.exponent) ((A'.test i).geometry.room sign r.band).domain := by
    intro i sign r hr; let V := coordinateFormulaEvaluation P j hPO (E_base i) (B.normalization i sign r hr) (by
        intro a ha
        cases a <;> simp [PacketFormula.normalization, PacketFormula.atoms, coordinateIsRaw, coordinateAtoms_sum] at ha ⊢)
    change FormulaEvaluation (coordinateOverlayEvaluation P j hPO (E_base i)) (PacketFormula.normalization sign r.band r.exponent) ((A'.test i).geometry.room sign r.band).domain; have hjet : V.jet = (B.normalization i sign r hr).jet := rfl; exact ⟨(by simpa only [coordinateFormulaMap_normalization, rooms i] using V.atom_domains), (B.normalization i sign r hr).jet, (by simpa only [hjet, coordinateFormulaMap_normalization, rooms i] using V.local_formula)⟩
  have normJet (i : ι) (sign : Bool) (r : NormalizationRequest m) (hr : r ∈ S.normalizations) :
      (norm' i sign r hr).jet = (B.normalization i sign r hr).jet := rfl
  have joinFactors_shift (i : ι) (j : Fin m) (z : ℂ) (V W : ℝ) (hW : V + c ≤ W)
      (hfac : JoinFactorsBoundedAt A_base E_base i j z V) :
      JoinFactorsBoundedAt A' E' i j z W := by
    have hVW : V ≤ W := (le_add_of_nonneg_right (a := V) hc_nn).trans hW
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign l α hjl _ word _ hzdom _
      rw [rooms] at hzdom
      have hsc := hfac.2.2.2 sign l l hjl le_rfl hzdom
      have hnn : 0 ≤ V := by
        have hlog := coordinate_logPlusNorm_nonnegative
          (((A_base.test i).geometry.determination sign l).scale l z)
        have habs := abs_nonneg (((A_base.test i).geometry.determination sign l).scale l z).re
        linarith
      exact (hcoordLog i sign ⟨l.castSucc, α⟩ word sign l z hzdom).trans (by linarith [hnn, hW])
    · intro sign l α node hjl hreq word hw hzdom demand hraw
      rw [rooms] at hzdom
      exact (hfac.2.1 sign l α node hjl (hReqBg hreq) word
        (coordinateOverlayWordToBase hSO hw) hzdom (backgroundAt demand) hraw).trans hVW
    · intro sign l node hjl word hw hzdom
      rw [rooms] at hzdom
      exact (hfac.2.2.1 sign l node hjl word (coordinateOverlayWordToBase hSO hw) hzdom).trans hVW
    · intro sign l l' hjl hll hzdom
      rw [rooms] at hzdom
      exact (hfac.2.2.2 sign l l' hjl hll hzdom).trans hVW
  let D' : FixedSourceLossData A' E' U := {
    normalization := norm'
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := by
      intro s' j hjoin
      rw [precision_eq s', lower_eq s']
      exact B.join_precision_room (toBaseIndex s') j ((toBaseIndex_joinIndex s').symm.trans hjoin)
  }
  let B' : DifferentiatedPacketBounds A' E' := {
    toUniformPacketBounds := U
    fixedSourceLossData := D'
    sourceLossEvent := by
      intro epsilon hε
      obtain ⟨K₀, H₀, hallowed, htail⟩ := B.sourceLossEvent epsilon hε
      refine ⟨max K₀ 0 + c, H₀, hallowed, ?_⟩
      intro K H hK hH
      have hmaxL : K₀ ≤ max K₀ 0 := le_max_left _ _
      have hmaxR : (0 : ℝ) ≤ max K₀ 0 := le_max_right _ _
      have hbaseK : K₀ ≤ K - c := by linarith [hmaxL, hK]
      have hsubnn : 0 ≤ K - c := by linarith [hmaxR, hK]
      obtain ⟨_, hrest⟩ := htail (K - c) H hbaseK hH
      refine ⟨by linarith [hc_nn, hsubnn], ?_⟩
      intro hcmp
      have hcmpOld : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
        fun e he => hcmp e (List.mem_append_left _ he)
      have Bold := hrest hcmpOld
      have pay {x y : ℝ} (h : x ≤ y + (K - c)) : x ≤ y + K := by linarith [hc_nn]
      exact {
        cost_large := by
          intro s' z hz hready
          rw [cost_eq s' z]
          exact Bold.cost_large (toBaseIndex s') z (activeOld s' hz) hready
        cutoff_raw_loss := by
          intro s' _ sign α word _ z hz _ _ _
          have hcost : 0 ≤ s'.term.cost z := (s'.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
          have hmul : 0 ≤ epsilon * s'.term.cost z := mul_nonneg hε.le hcost
          exact (hcoordLog s'.member sign α word s'.sign s'.band z ((A_base.test s'.member).weaken_domain_subset hSO (PacketSourceIndex.mem_room_of_mem_active hz))).trans
            (by linarith [hmul, hsubnn])
        cutoff_background_raw_loss := by
          intro s' hjoin sign l α node hreq word hw z hz hready demand hdom
          have hjoinOld := (toBaseIndex_joinIndex s').symm.trans hjoin
          have h := Bold.cutoff_background_raw_loss (toBaseIndex s') hjoinOld sign l α node
            (hReqBg hreq) word (coordinateOverlayWordToBase hSO hw) z (activeOld s' hz) hready (backgroundAt demand) hdom
          rw [← cost_eq s' z] at h
          exact pay h
        cutoff_background_loss := by
          intro s' hjoin node word hw z hz hready
          have hjoinOld := (toBaseIndex_joinIndex s').symm.trans hjoin
          have h := Bold.cutoff_background_loss (toBaseIndex s') hjoinOld node word
            (coordinateOverlayWordToBase hSO hw) z (activeOld s' hz) hready
          rw [← cost_eq s' z] at h
          exact pay h
        cutoff_rule_loss := by
          intro s' rule r hr hd hl cos hc hrule word hw z hz hready
          obtain ⟨r', hr', hd', hl', cos', hc', hruleOld⟩ :=
            toBaseIndex_cutoff s' rule ⟨r, hr, hd, hl, cos, hc, hrule⟩
          have h := Bold.cutoff_rule_loss (toBaseIndex s') rule r' hr' hd' hl' cos' hc' hruleOld
            word (coordinateOverlayWordToBase hSO hw) z (activeOld s' hz) hready
          rw [← cost_eq s' z] at h
          exact pay h
        cutoff_normalization_loss := by
          intro s' hjoin r hr hband word hw z hz hready
          have hjoinOld := (toBaseIndex_joinIndex s').symm.trans hjoin
          have h := Bold.cutoff_normalization_loss (toBaseIndex s') hjoinOld r hr hband word
            (coordinateOverlayWordToBase hSO hw) z (activeOld s' hz) hready
          rw [normJet s'.member s'.sign r hr]
          rw [← cost_eq s' z] at h
          exact pay h
        cutoff_scale_loss := by
          intro s' hjoin sign l l' hll z hz hready hdom
          have hjoinOld := (toBaseIndex_joinIndex s').symm.trans hjoin
          have h := Bold.cutoff_scale_loss (toBaseIndex s') hjoinOld sign l l' hll z
            (activeOld s' hz) hready (by rwa [rooms] at hdom)
          rw [← cost_eq s' z] at h
          exact pay h
        join_normalization_loss := by
          intro s' j hjoin r hr hband word hw z hz hready hcollar
          have hjoinOld := (toBaseIndex_joinIndex s').symm.trans hjoin
          have h := Bold.join_normalization_loss (toBaseIndex s') j hjoinOld r hr hband word
            (coordinateOverlayWordToBase hSO hw) z (activeOld s' hz) hready (by rwa [rooms] at hcollar)
          rw [normJet s'.member s'.sign r hr]
          exact pay h
        later_join_normalization_loss := by
          intro s' j hjoin r hr hlt word hw z hz hready hdom
          have hjoinOld := (toBaseIndex_joinIndex s').symm.trans hjoin
          have h := Bold.later_join_normalization_loss (toBaseIndex s') j hjoinOld r hr hlt word
            (coordinateOverlayWordToBase hSO hw) z (activeOld s' hz) hready (by rwa [rooms] at hdom)
          rw [normJet s'.member s'.sign r hr]
          exact pay h
        join_factor_loss := by
          intro s' j hjoin z hz hready
          have hjoinOld := (toBaseIndex_joinIndex s').symm.trans hjoin
          have hfac := Bold.join_factor_loss (toBaseIndex s') j hjoinOld z (activeOld s' hz) hready
          have hW : (epsilon * (A_base.test s'.member).path.joinCost j z.re + (K - c)) + c ≤
              epsilon * (A'.test s'.member).path.joinCost j z.re + K := by
            rw [ep s'.member]
            apply le_of_eq
            ring
          exact joinFactors_shift s'.member j z _ _ hW hfac
      }
    background_transition := by
      intro node sign l t ht matchAt
      exact coordinateBackgroundTransitionMap P j hPO E_base hReadyAny hBconst
        (B.background_transition node sign l t (hSO.2.2.2.2.2.2.1 t ht) matchAt)
    background_label_transition := by
      intro node sign l α t ht hα hreq
      exact coordinateBackgroundLabelTransitionMap P j hPO E_base hReadyAny hBconst
        (B.background_label_transition node sign l α t (hSO.2.2.2.2.2.2.1 t ht) hα (RequestBoundsRestriction.requestedBackgroundTransition_refines hSO hreq))
    differentiated_background_join := by
      intro i sign l hl node word hw z hz hr
      exact (B.differentiated_background_join i sign l hl node word
        (coordinateOverlayWordToBase hSO hw) z (by rwa [rooms] at hz) (hReadyB i z.re hr)).trans
        (mul_le_mul_of_nonneg_right hBconst (Real.exp_pos _).le)
  }
  have hOutput : PreparedBoundsOutput B B' := {
    safe_columns := hSafe
    sources := by
      intro s' hjoin
      let s := toBaseIndex s'
      have hjoinOld : s.term.mechanism.joinIndex = none := (toBaseIndex_joinIndex s').symm.trans hjoin
      obtain ⟨hm, hs, hb⟩ := toBaseIndex_fields s'
      exact ⟨s, hjoinOld, hm, hs, hb, fun z hz => activeOld s' hz, fun z hz => cost_eq s' z⟩
    joins := by
      intro s' l hjoin
      let s := toBaseIndex s'
      have hjoinOld : s.term.mechanism.joinIndex = some l := (toBaseIndex_joinIndex s').symm.trans hjoin
      obtain ⟨hm, hs, hb⟩ := toBaseIndex_fields s'
      refine ⟨s, hjoinOld, hm, hs, hb, fun z hz => activeOld s' hz, ?_⟩
      rw [precision_eq, lower_eq]
    loss_transport := by
      refine ⟨(1 : ℝ), c, zero_le_one, hc_nn, ?_, ?_⟩
      · intro eta cBase _ _ i sign j z cost hzRoom hAt
        rw [one_mul, one_mul]
        unfold DifferentiatedPacketBounds.LossControlledAt
          SourceControlledPacketBounds.LossControlledAt NumericalLossFactorsAt at hAt ⊢
        rcases hAt with ⟨⟨_, hbgraw, hbg, hnorm⟩, hscale⟩
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro sign' α _ word _ _
          have hsc := hscale sign j j le_rfl hzRoom
          have hnn : 0 ≤ eta * cost + cBase := by
            have hlog := coordinate_logPlusNorm_nonnegative
              (((A_base.test i).geometry.determination sign j).scale j z)
            have habs := abs_nonneg (((A_base.test i).geometry.determination sign j).scale j z).re
            linarith
          exact (hcoordLog i sign' α word sign j z hzRoom).trans (by linarith [hnn])
        · intro sign' j' α l hreq word hw demand hdom
          exact (hbgraw sign' j' α l (hReqBg hreq) word (coordinateOverlayWordToBase hSO hw) (backgroundAt demand) hdom).trans
            (by linarith [hc_nn])
        · intro node word hw
          exact (hbg node word (coordinateOverlayWordToBase hSO hw)).trans (by linarith [hc_nn])
        · intro r hr hband word hw
          rw [normJet i sign r hr]
          exact (hnorm r hr hband word (coordinateOverlayWordToBase hSO hw)).trans (by linarith [hc_nn])
        · intro sign' j' l hjl hz
          exact (hscale sign' j' l hjl (by rwa [rooms] at hz)).trans (by linarith [hc_nn])
      · intro eta cBase _ _ i j z hfac
        rw [one_mul, one_mul]
        have hW : (eta * (A_base.test i).path.joinCost j z.re + cBase) + c ≤
            eta * (A'.test i).path.joinCost j z.re + (cBase + c) := by
          rw [ep i]
          apply le_of_eq
          ring
        exact joinFactors_shift i j z _ _ hW hfac
  }
  exact ⟨B', hOutput, rfl, rfl, rfl, rfl, toBaseIndex, fun s =>
    ⟨(toBaseIndex_fields s).1, (toBaseIndex_fields s).2.1,
      (toBaseIndex_fields s).2.2, (pull s).1, precision_eq s, lower_eq s,
      toBaseIndex_joinIndex s, (pull s).2.2.2.2.2⟩⟩

/-- Differentiated coordinate bounds with the prepared source-loss transport. -/
theorem coordinate_boundsOfBase (P : RealPacketField Tag F n b) (j : Fin n) (ι : Type)
    (R O : PacketRequest m n k b) (hPO : (coordinatePrepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation P.core (A_base.test i))
    (B : DifferentiatedPacketBounds A_base E_base) :
    ∃ B' : DifferentiatedPacketBounds (coordinateOverlayFamily hPO A_base)
        (fun i => coordinateOverlayEvaluation P j hPO (E_base i)),
      PreparedBoundsOutput B B' :=
  Exists.imp (fun _ h => h.1)
    (coordinate_boundsOfBase_numerical P j ι R O hPO A_base E_base B)

end Hilbert16.OrdinaryPacketPackages
