import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionEvaluations
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionPreparedEvaluations
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Defects
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-! # Transport of the retained background formulas and source decompositions -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def atomMap (P : RealPacketField Tag F n b) (I : Input n b) : PacketAtom P.core → PacketAtom (I.core P)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign l l' => .background sign l l'
  | .logarithm sign l l' => .logarithm sign l l'
  | .cutoff c => .cutoff c
def atomUnmap (P : RealPacketField Tag F n b) (I : Input n b) : PacketAtom (I.core P) → PacketAtom P.core
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign l l' => .background sign l l'
  | .logarithm sign l l' => .logarithm sign l l'
  | .cutoff c => .cutoff c
theorem atomUnmap_map (P : RealPacketField Tag F n b) (I : Input n b) (a : PacketAtom P.core) : atomUnmap P I (atomMap P I a) = a := by cases a <;> rfl
def formulaMap (P : RealPacketField Tag F n b) (I : Input n b) : PacketFormula P.core → PacketFormula (I.core P)
  | .constant c => .constant c
  | .coordinate a => .coordinate a
  | .atom a => .atom (atomMap P I a)
  | .add f g => .add (formulaMap P I f) (formulaMap P I g)
  | .mul f g => .mul (formulaMap P I f) (formulaMap P I g)
  | .inv f => .inv (formulaMap P I f)
  | .exp f => .exp (formulaMap P I f)
  | .differentiate a f => .differentiate a (formulaMap P I f)
theorem formulaMap_atoms (P : RealPacketField Tag F n b) (I : Input n b) (f : PacketFormula P.core) : (formulaMap P I f).atoms = f.atoms.map (atomMap P I) := by induction f <;> simp [formulaMap, PacketFormula.atoms, *]
theorem formulaMap_eval (P : RealPacketField Tag F n b) (I : Input n b) (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ) (f : PacketFormula P.core) : (formulaMap P I f).eval (fun a x => v (atomUnmap P I a) x) = f.eval v := by induction f <;> simp [formulaMap, PacketFormula.eval, atomUnmap_map, *]
theorem formulaMap_sum (P : RealPacketField Tag F n b) (I : Input n b) (fs : List (PacketFormula P.core)) : formulaMap P I (PacketFormula.sum fs) = PacketFormula.sum (fs.map (formulaMap P I)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => change PacketFormula.add (formulaMap P I f) (formulaMap P I (PacketFormula.sum fs)) = _; rw [ih]; rfl
theorem atoms_sum {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) : (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih => change (PacketFormula.add f (PacketFormula.sum fs)).atoms = f.atoms ++ fs.flatMap PacketFormula.atoms; simp [PacketFormula.atoms, ih]
theorem formulaMap_regular (P : RealPacketField Tag F n b) (I : Input n b) (v : PacketAtom P.core → ComplexSpace (n + k) → ℂ) (f : PacketFormula P.core) : (formulaMap P I f).RegularAt (fun a x => v (atomUnmap P I a) x) = f.RegularAt v := by induction f <;> simp [formulaMap, PacketFormula.RegularAt, formulaMap_eval, atomUnmap_map, *]
theorem formulaMap_normalization (P : RealPacketField Tag F n b) (I : Input n b) (sign : Bool) (l : Fin m) (ν : Space m) : formulaMap P I (PacketFormula.normalization (C := P.core) sign l ν) = PacketFormula.normalization (C := I.core P) sign l ν := by simp only [PacketFormula.normalization]; change PacketFormula.exp (formulaMap P I (PacketFormula.sum _)) = _; rw [formulaMap_sum, List.map_ofFn]; rfl
theorem formulaMap_backgroundTransition (P : RealPacketField Tag F n b) (I : Input n b) (node : Fin m) (sign : Bool) (l : Fin m) (terms : List ℝ) : formulaMap P I (PacketFormula.backgroundTransition (C := P.core) node sign l terms) = PacketFormula.backgroundTransition (C := I.core P) node sign l terms := by simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg]; change PacketFormula.add _ (PacketFormula.mul _ (formulaMap P I (PacketFormula.sum _))) = _; rw [formulaMap_sum, List.map_map]; rfl
theorem formulaMap_backgroundLabelTransition (P : RealPacketField Tag F n b) (I : Input n b) (node : Fin m) (sign : Bool) (l : Fin m) (α : Space l.val) (terms : List ℝ) : formulaMap P I (PacketFormula.backgroundLabelTransition (C := P.core) node sign l α terms) = PacketFormula.backgroundLabelTransition (C := I.core P) node sign l α terms := by simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg]; change PacketFormula.add _ (PacketFormula.mul _ (formulaMap P I (PacketFormula.sum _))) = _; rw [formulaMap_sum, List.map_map]; rfl
def isRaw {C : PacketCore Tag F n b} : PacketAtom C → Prop
  | .raw _ _ => True
  | _ => False
theorem logPlusNorm_nonnegative (z : ℂ) : 0 ≤ logPlusNorm z := by unfold logPlusNorm; exact Real.log_nonneg (le_max_left 1 ‖z‖)
theorem overlayWordToBase {R O : PacketRequest m n k b}
    (hSO : (R.overlay O).Refines O) {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (R.overlay O).derivatives) : word ∈ O.derivatives := hSO.2.2.1 hw
theorem atomMap_domain_eq (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) (a : PacketAtom P.core) (ha : ¬ isRaw a) : (atomMap P I a).domain (I.overlayEvaluation P hPO E) = a.domain E := by
  have hroom := fun sign j => T.weaken_room_of_backstep (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) rfl sign j
  cases a with
  | raw => exact (ha trivial).elim
  | background sign j _ => exact congrArg (fun r => r.domain) (hroom sign j)
  | logarithm sign j _ => exact congrArg (fun r => r.domain) (hroom sign j)
  | _ => rfl
def mechanismMap (P : RealPacketField Tag F n b) (I : Input n b) {l : Fin m} : SourceMechanism P.core l → SourceMechanism (I.core P) l
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join i hi => .join i hi
theorem mechanismMap_joinIndex (P : RealPacketField Tag F n b) (I : Input n b) {l : Fin m} (μ : SourceMechanism P.core l) : (mechanismMap P I μ).joinIndex = μ.joinIndex := by cases μ <;> rfl
theorem mechanismMap_eq_cutoff (P : RealPacketField Tag F n b) (I : Input n b) {l : Fin m} {μ : SourceMechanism P.core l} {c : P.core.Cutoff} {r : Fin m} {hr : r < l} {hd : r ∉ Set.range F.freeNode} {hl : ∀ v, v < l → F.coefficient r v = 0} {cos : Option (Fin m)} {hc : ∀ v, cos = some v → l ≤ v} (h : mechanismMap P I μ = .cutoff c r hr hd hl cos hc) : μ = .cutoff c r hr hd hl cos hc := by
  cases μ with
  | cutoff c' r' hr' hd' hl' cos' hc' => simp only [mechanismMap, SourceMechanism.cutoff.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | join v hv => simp [mechanismMap] at h
theorem mechanismMap_baseline (P : RealPacketField Tag F n b) (I : Input n b) {l : Fin m} (μ : SourceMechanism P.core l) (sign : Bool) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {T : PacketTest F n b O} : (mechanismMap P I μ).baseline sign (T.weaken (PacketRequest.overlay_refines_right ((I.refines R).trans hPO))) = μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i hi => rfl
theorem mechanismMap_region (P : RealPacketField Tag F n b) (I : Input n b) {l : Fin m} (μ : SourceMechanism P.core l) (sign : Bool) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) : (mechanismMap P I μ).region (I.overlayEvaluation P hPO E) sign = μ.region E sign := by
  cases μ with
  | cutoff => rfl
  | join i _ => exact congrArg (fun r => r.collar) (T.weaken_room_of_backstep (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) rfl sign i)
def sourceMap (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι) {H₀ H₁ : RateThreshold m} (hReady : ∀ (path : FreePath F) (u : ℝ), H₁.Ready path u → H₀.Ready path u) {sign : Bool} {l : Fin m} (S : PacketSource (E i) sign l H₀) : PacketSource (I.overlayEvaluation P hPO (E i)) sign l H₁ := {
  mechanism := mechanismMap P I S.mechanism, value := S.value
  support := by rw [mechanismMap_region P I S.mechanism sign hPO (E i)]; exact S.support
  cost := S.cost, costLower := S.costLower, costLower_positive := S.costLower_positive
  cost_comparison := by intro z hz hr hv; rw [mechanismMap_baseline P I S.mechanism sign hPO]; exact S.cost_comparison z ((A.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) hz) (hReady _ z.re hr) hv
  cost_positive := by intro z hz hr hv; exact S.cost_positive z ((A.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) hz) (hReady _ z.re hr) hv
  prefactor := S.prefactor, prefactor_positive := S.prefactor_positive, precision := S.precision, precision_positive := S.precision_positive
  estimate := by intro z hz hr; exact S.estimate z ((A.test i).weaken_domain_subset (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) hz) (hReady _ z.re hr)
}
theorem atomMap_defect_eq (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) (a : PacketAtom P.core) (ha : ¬ isRaw a) (word : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) : liftedDefect ((atomMap P I a).evaluation (I.overlayEvaluation P hPO E)) word dir = liftedDefect (a.evaluation E) word dir := by cases a <;> first | exact (ha trivial).elim | rfl
def decompositionMap (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι) {H₀ H₁ : RateThreshold m} (hReady : ∀ (path : FreePath F) (u : ℝ), H₁.Ready path u → H₀.Ready path u) {sign : Bool} {l : Fin m} {a : PacketAtom P.core} (ha : ¬ isRaw a) {word : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)} (D : SourceDecomposition (E i) sign l a word dir H₀) : SourceDecomposition (I.overlayEvaluation P hPO (E i)) sign l (atomMap P I a) word dir H₁ := by
  have ref := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
  have region :
      ((I.overlayFamily hPO A).test i).sourceRegion H₁ sign l (atomMap P I a) ⊆
        (A.test i).sourceRegion H₀ sign l a := by
    cases a <;> exact RequestBoundsRestriction.sourceRegion_refines
      (U := (I.overlayFamily hPO A).test i) ref
      ((A.test i).ownerRegion_weaken_subset ref) le_rfl (hReady (A.test i).path)
  refine ⟨D.count, fun q => sourceMap P I hPO E i hReady (D.source q),
    ?_, ?_, D.root_count⟩
  · rw [atomMap_domain_eq P I hPO (E i) a ha]
    exact region.trans D.atom_domain
  · intro z hz
    rw [atomMap_defect_eq P I hPO (E i) a ha word dir]
    exact D.exact_sum z (region hz)
def formulaEvaluation (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) {f : PacketFormula P.core} {D : Set ℂ} (V : FormulaEvaluation E f D) (hf : ∀ a, a ∈ f.atoms → ¬ isRaw a) : FormulaEvaluation (I.overlayEvaluation P hPO E) (formulaMap P I f) D := by
  refine ⟨?_, V.jet, ?_⟩
  · intro a ha; rw [formulaMap_atoms] at ha; rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩; rw [atomMap_domain_eq P I hPO E a₀ (hf a₀ ha₀)]; exact V.atom_domains a₀ ha₀
  · intro z hz
    obtain ⟨W, v, hW, hzin, hreps, hregular, hjet⟩ := V.local_formula z hz; refine ⟨W, fun a x => v (atomUnmap P I a) x, hW, hzin, ?_, ?_, ?_⟩
    · intro a ha
      rw [formulaMap_atoms] at ha; rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      cases a₀ with
      | raw sign α => exact (hf _ ha₀ trivial).elim
      | backgroundRaw node sign α => exact hreps (.backgroundRaw node sign α) ha₀
      | background sign l l' => exact hreps (.background sign l l') ha₀
      | logarithm sign l l' => exact hreps (.logarithm sign l l') ha₀
      | cutoff c => exact hreps (.cutoff c) ha₀
    · intro x hx; rw [formulaMap_regular]; exact hregular x hx
    · intro w; rw [formulaMap_eval]; exact hjet w
def backgroundTransitionMap (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) {node : Fin m} {sign : Bool} {l : Fin m} {M : ℝ} {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ} (hReady : ∀ (path : FreePath F) (u : ℝ), H₁.Ready path u → H₀.Ready path u) (hK : K₀ ≤ K₁) (U : UniformBackgroundTransition A E node sign l M H₀ K₀) : UniformBackgroundTransition (I.overlayFamily hPO A) (fun i => I.overlayEvaluation P hPO (E i)) node sign l M H₁ K₁ := by
  have ref := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
  have sub (i : ι) :
      ((I.overlayFamily hPO A).test i).admittedRegion H₁ sign l .fringe ⊆
        (A.test i).admittedRegion H₀ sign l .fringe :=
    fun _ hz => ⟨(A.test i).weaken_fringe_subset ref hz.1, hz.2.1, hReady _ _ hz.2.2⟩
  refine ⟨U.truncation, U.cutoff_positive, U.truncation_terms, ?_, ?_, ?_⟩
  · intro i
    let x := (U.evaluation i).restrict (sub i)
    let y := formulaEvaluation P I hPO (E i) x (by
      intro a ha
      cases a <;> simp [isRaw, PacketFormula.backgroundTransition,
        PacketFormula.atoms, PacketFormula.sub, PacketFormula.neg, atoms_sum] at ha ⊢)
    have jets : y.jet = x.jet := rfl
    exact ⟨by simpa only [formulaMap_backgroundTransition, Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken] using! y.atom_domains,
      x.jet, by simpa only [jets, formulaMap_backgroundTransition, Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken] using! y.local_formula⟩
  · intro i word hw z hz
    exact (U.estimate i word (overlayWordToBase ref hw) z (sub i hz)).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
  · intro i next word hw z hz
    exact U.zero_child i next word (overlayWordToBase ref hw) z (sub i hz)
def backgroundLabelTransitionMap (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) {node : Fin m} {sign : Bool} {l : Fin m} {α : Space l.val} {M : ℝ} {H₀ H₁ : RateThreshold m} {K₀ K₁ : ℝ} (hReady : ∀ (path : FreePath F) (u : ℝ), H₁.Ready path u → H₀.Ready path u) (hK : K₀ ≤ K₁) (U : UniformBackgroundLabelTransition A E node sign l α M H₀ K₀) : UniformBackgroundLabelTransition (I.overlayFamily hPO A) (fun i => I.overlayEvaluation P hPO (E i)) node sign l α M H₁ K₁ := by
  have ref := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
  have sub (i : ι) :
      ((I.overlayFamily hPO A).test i).admittedRegion H₁ sign l .fringe ⊆
        (A.test i).admittedRegion H₀ sign l .fringe :=
    fun _ hz => ⟨(A.test i).weaken_fringe_subset ref hz.1, hz.2.1, hReady _ _ hz.2.2⟩
  refine ⟨U.truncation, U.truncation_terms, ?_, ?_⟩
  · intro i
    let x := (U.evaluation i).restrict (sub i)
    let y := formulaEvaluation P I hPO (E i) x (by
      intro a ha
      cases a <;> simp [isRaw, PacketFormula.backgroundLabelTransition,
        PacketFormula.atoms, PacketFormula.sub, PacketFormula.neg, atoms_sum] at ha ⊢)
    have jets : y.jet = x.jet := rfl
    exact ⟨by simpa only [formulaMap_backgroundLabelTransition, Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken] using! y.atom_domains,
      x.jet, by simpa only [jets, formulaMap_backgroundLabelTransition, Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken] using! y.local_formula⟩
  · intro i word hw z hz
    exact (U.estimate i word (overlayWordToBase ref hw) z (sub i hz)).trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
theorem sourceObjectToBase (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hSO : (R.overlay O).Refines O) {a : PacketAtom (I.core P)} {sign : Bool} {l : Fin m} (ha : RequestedSourceObject (R.overlay O) sign l a) : RequestedSourceObject O sign l (atomUnmap P I a) := by
  rcases ha with ⟨α, rfl, hα⟩ | ⟨node, rfl⟩ | ⟨node, α, rfl, hα⟩
  · exact Or.inl ⟨α, rfl, RequestBoundsRestriction.requestedMainLabel_refines hSO hα⟩
  · exact Or.inr (Or.inl ⟨node, rfl⟩)
  · exact Or.inr (Or.inr ⟨node, α, rfl, RequestedBackgroundLabel.mono hSO hα⟩)
def rawDecompositionChoice (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι) (sign : Bool) (l : Fin m) (s : Bool) (α : PacketLabel m) (ha : RequestedSourceObject (C := I.core P) (R.overlay O) sign l (.raw s α)) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.overlay O).derivatives) (dir : DefectDirection (n + k)) (H : RateThreshold m)
    (cover : ∀ z : ℂ, (A.test i).InWindow H z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) : SourceDecomposition (I.overlayEvaluation P hPO (E i)) sign l (.raw s α) word dir H := Classical.choose (I.raw_sourceDecomposition P (I.overlayEvaluation P hPO (E i)) sign l s α ha word dir H
      (fun z hz => coverAt_preparedOverlayEvaluation
        (ComplexContinuation.functionPreparedEvaluate_coverage I P) hPO (E i) (cover z hz)))
theorem rawDecompositionChoice_count (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι) (sign : Bool) (l : Fin m) (s : Bool) (α : PacketLabel m) (ha : RequestedSourceObject (C := I.core P) (R.overlay O) sign l (.raw s α)) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.overlay O).derivatives) (dir : DefectDirection (n + k)) (H : RateThreshold m)
    (cover : ∀ z : ℂ, (A.test i).InWindow H z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) : (rawDecompositionChoice P I hPO E i sign l s α ha word hw dir H cover).count = 0 := Classical.choose_spec (I.raw_sourceDecomposition P (I.overlayEvaluation P hPO (E i)) sign l s α ha word dir H
      (fun z hz => coverAt_preparedOverlayEvaluation
        (ComplexContinuation.functionPreparedEvaluate_coverage I P) hPO (E i) (cover z hz)))
def outputSources (P : RealPacketField Tag F n b) (I : Input n b) {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O) (hSO : (R.overlay O).Refines O) {ι : Type} {A : ControlledPacketTests F b O ι} (E : ∀ i, PacketEvaluation P.core (A.test i)) (B : DifferentiatedPacketBounds A E) (H : RateThreshold m) (hReady : ∀ (path : FreePath F) (u : ℝ), H.Ready path u → B.threshold.Ready path u) (i : ι) (sign : Bool) (l : Fin m) (a : PacketAtom (I.core P)) (ha : RequestedSourceObject (R.overlay O) sign l a) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.overlay O).derivatives) (dir : DefectDirection (n + k)) : SourceDecomposition (I.overlayEvaluation P hPO (E i)) sign l a word dir H := by
  cases a with
  | raw s α =>
    exact rawDecompositionChoice P I hPO E i sign l s α ha word hw dir H
      (fun z hz => B.coverage i z ⟨hz.1, hReady _ _ hz.2⟩)
  | backgroundRaw node s α => have hbase := sourceObjectToBase P I hSO ha; have D := B.toUniformPacketBounds.sources i sign l (atomUnmap P I (.backgroundRaw node s α)) hbase word (overlayWordToBase hSO hw) dir; have D' := decompositionMap P I hPO E i hReady (by simp [isRaw, atomUnmap]) D; exact D'
  | background s l' node => have hbase := sourceObjectToBase P I hSO ha; have D := B.toUniformPacketBounds.sources i sign l (atomUnmap P I (.background s l' node)) hbase word (overlayWordToBase hSO hw) dir; have D' := decompositionMap P I hPO E i hReady (by simp [isRaw, atomUnmap]) D; exact D'
  | logarithm s l' node => exact False.elim (by simpa [RequestedSourceObject] using ha)
  | cutoff c => exact False.elim (by simpa [RequestedSourceObject] using ha)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
