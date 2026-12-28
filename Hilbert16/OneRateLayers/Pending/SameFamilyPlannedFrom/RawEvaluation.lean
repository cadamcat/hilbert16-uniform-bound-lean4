import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
noncomputable section

namespace Hilbert16.OneRateLayers.PlannedFrom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

private def inputDomain (T : PacketTest F n b R) : Set ℂ :=
  T.ordinary.domain ∩ T.path.domain

private theorem input_continuous (T : PacketTest F n b R) :
    ContinuousOn T.input (inputDomain T) := by
  have ho := T.ordinary.holomorphic.continuousOn.mono (inter_subset_left :
    inputDomain T ⊆ T.ordinary.domain)
  have hf := T.path.freeLog_analytic.continuousOn.mono (inter_subset_right :
    inputDomain T ⊆ T.path.domain)
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [inputDomain, PacketTest.input, Fin.append_left, Function.comp_def] using
      (continuous_apply i).comp_continuousOn ho
  · intro i
    simpa only [inputDomain, PacketTest.input, Fin.append_right, Function.comp_def] using
      Complex.continuous_exp.comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

private def representedSet {N : ℕ} (g : LiftedFunction Tag N) (t : Tag) : Set (ComplexSpace N) :=
  {x | ∃ r, g.tag r = t ∧ x ∈ g.domain r}

private theorem representedSet_open {N : ℕ} (g : LiftedFunction Tag N) (t : Tag) :
    IsOpen (representedSet g t) := by
  have h : representedSet g t = ⋃ r, ⋃ (_ : g.tag r = t), g.domain r := by
    ext x
    simp [representedSet]
  rw [h]
  exact isOpen_iUnion (fun r => isOpen_iUnion (fun _ => g.domain_open r))

private def rawDomain (T : PacketTest F n b R) (g : LiftedFunction Tag (n + k))
    (t : Tag) : Set ℂ := inputDomain T ∩ T.input ⁻¹' representedSet g t

private theorem rawDomain_open (T : PacketTest F n b R) (g : LiftedFunction Tag (n + k))
    (t : Tag) : IsOpen (rawDomain T g t) :=
  (input_continuous T).isOpen_inter_preimage
    (T.ordinary.domain_open.inter T.path.domain_open) (representedSet_open g t)

private theorem representative_jets {N : ℕ} (g : LiftedFunction Tag N)
    {r s : g.Representative} {x : ComplexSpace N} (hr : x ∈ g.domain r)
    (hs : x ∈ g.domain s) (ht : g.tag r = g.tag s)
    (w : List (ComplexDerivativeSlot N)) :
    complexIndependentJet w (g.value r) x = complexIndependentJet w (g.value s) x := by
  have hopen := (g.domain_open r).inter (g.domain_open s)
  have heq : EqOn (g.value r) (g.value s) (g.domain r ∩ g.domain s) :=
    fun _ hy => g.overlap r s ht hy
  have aux (w : List (ComplexDerivativeSlot N)) :
      EqOn (complexIndependentJet w (g.value r))
        (complexIndependentJet w (g.value s)) (g.domain r ∩ g.domain s) := by
    induction w with
    | nil => exact heq
    | cons slot w ih =>
      intro y hy
      simp only [complexIndependentJet]
      rw [(ih.eventuallyEq_of_mem (hopen.mem_nhds hy)).fderiv_eq]
  exact aux w ⟨hr, hs⟩

private def pointEvaluation (T : PacketTest F n b R) (g : LiftedFunction Tag (n + k))
    (t : Tag) : LiftedEvaluation g (rawDomain T g t) T.input := by
  classical
  let r := fun z (hz : z ∈ rawDomain T g t) => Classical.choose hz.2
  have hr := fun z (hz : z ∈ rawDomain T g t) => Classical.choose_spec hz.2
  refine {
    lift := t
    jet := fun w z => if hz : z ∈ rawDomain T g t then
      complexIndependentJet w (g.value (r z hz)) (T.input z) else 0
    locally_represented := ?_ }
  intro z hz
  have hinput := (input_continuous T).mono (inter_subset_left : rawDomain T g t ⊆ inputDomain T)
  have hpre : T.input ⁻¹' g.domain (r z hz) ∈ 𝓝 z :=
    (hinput z hz).continuousAt ((rawDomain_open T g t).mem_nhds hz) |>.preimage_mem_nhds
      ((g.domain_open (r z hz)).mem_nhds (hr z hz).2)
  obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.mp hpre
  refine ⟨W, r z hz, hWo, hzW, (hr z hz).1, fun y hy => ⟨hW hy.1, ?_⟩⟩
  intro w
  simp only [dite_eq_left hy.2]
  exact representative_jets g (hr y hy.2).2 (hW hy.1)
    ((hr y hy.2).1.trans (hr z hz).1.symm) w

private theorem sameSourceJets {N : ℕ} {g h : LiftedFunction Tag N} (hgh : g = h)
    {D V : Set ℂ} {input : ℂ → ComplexSpace N}
    (e : LiftedEvaluation g D input) (v : LiftedEvaluation h V input)
    (hl : e.lift = v.lift) {z : ℂ} (hz : z ∈ D) (hv : z ∈ V)
    (w : List (ComplexDerivativeSlot N)) : e.jet w z = v.jet w z := by
  cases hgh
  obtain ⟨W, r, _, hzW, ht, hr⟩ := e.locally_represented z hz
  obtain ⟨V', s, _, hzV, ht', hs⟩ := v.locally_represented z hv
  have hr' := hr z ⟨hzW, hz⟩
  have hs' := hs z ⟨hzV, hv⟩
  exact (hr'.2 w).trans ((representative_jets g hr'.1 hs'.1
    (ht.trans (hl.trans ht'.symm)) w).trans (hs'.2 w).symm)

private def rawLift {core : PacketCore Tag F n b} {T : PacketTest F n b R}
    (seed : PacketFlagEvaluation core T) (terminal : Bool → Tag)
    (sign : Bool) (α : PacketLabel m) : Tag :=
  if h : α.1.val < m then seed.lift sign ⟨α.1.val, h⟩ else terminal sign

private theorem prefix_label (α : PacketLabel m) (j : Fin m) (hj : j.castSucc = α.1) :
    α = ⟨j.castSucc, hj.symm ▸ α.2⟩ := by
  rcases α with ⟨l, α⟩
  dsimp only at hj ⊢
  cases hj
  rfl

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
  {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension C}

/-- Evaluate covered raw labels at the seed band lifts and a prescribed
terminal determination. The supplied raw source provides representatives at
that determination on the covered inputs.
Source: 04-calculus.tex:90–109; 03-separation.tex:106–112. -/
theorem rawEvaluation_exists_with_terminalLift_eventually (J : FlagRawJet A word array E)
    (hm : 0 < m)
    (T : PacketTest F n b R) (seed : PacketFlagEvaluation (J.toCore hm) T)
    (terminal : Bool → FlagLift F) (H : RateThreshold m) (hcov : ChartCovered J T H)
    (hready : ∀ᶠ u in atTop, H.Ready T.path u)
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hretag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s) :
    ∃ raw : PacketRawEvaluation seed, raw.terminalLift = terminal ∧
      raw.coverageThreshold = H ∧
      ∀ sign α z, (∃ sign' j, z ∈ (T.geometry.room sign' j).domain) →
        ∀ r : (J.raw sign α).Representative, T.input z ∈ (J.raw sign α).domain r →
          z ∈ raw.domain sign α := by
  classical
  let lift := rawLift seed terminal
  let D := fun sign α => rawDomain T (J.raw sign α) (lift sign α)
  have hinput (sign : Bool) (j : Fin m) {z : ℂ}
      (hz : z ∈ (T.geometry.room sign j).domain) : z ∈ inputDomain T :=
    ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign j hz⟩
  have hbackground (l : Fin m) (sign : Bool) (α : PacketLabel m)
      (roomSign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room roomSign j).domain) :
      z ∈ rawDomain T (((J.toCore hm).backgroundAtlas l).raw sign α) (lift sign α) := by
    refine ⟨hinput roomSign j hz, lift sign α, rfl, ?_⟩
    change complexOrdinaryPart (T.input z) ∈ E.domain
    have hi : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input]
    rw [hi]
    exact hroom (T.room_ordinary_range hz).2
  have hcovered (sign : Bool) (α : PacketLabel m)
      {z : ℂ} (hwin : T.InWindow H z.re) (hdem : T.MainDemandAt R sign α z)
      (hz : z ∈ inputDomain T) : z ∈ D sign α := by
    obtain ⟨r, _, hr⟩ := hcov sign α z hwin hdem
    obtain ⟨s, ht, hs⟩ := hretag sign α r (lift sign α) (T.input z) hr
    exact ⟨ hz, s, ht, hs⟩
  refine ⟨{
    domain := D
    domain_open := fun sign α => rawDomain_open T _ _
    raw := fun sign α => pointEvaluation T (J.raw sign α) (lift sign α)
    coverageThreshold := H
    coverage_ready := hready
    requested_band := fun sign j α hl z hz =>
      hcovered sign ⟨j.castSucc, α⟩ hz.2 (Or.inl ⟨j, α, rfl, hl, hz.1⟩)
        (hinput sign j (T.ownerRegion_subset_domain sign j .band hz.1))
    raw_lift := by intro sign j α; simp [pointEvaluation, lift, rawLift]
    backgroundRawDomain := fun l sign α => rawDomain T (((J.toCore hm).backgroundAtlas l).raw sign α) (lift sign α)
    backgroundRawDomain_open := fun l sign α => rawDomain_open T _ _
    backgroundRaw := fun l sign α => pointEvaluation T (((J.toCore hm).backgroundAtlas l).raw sign α) (lift sign α)
    backgroundRaw_lift := by intro l sign j α; simp [pointEvaluation, lift, rawLift]
    terminalLift := terminal
    raw_terminal_lift := by intro sign ν; simp [pointEvaluation, lift, rawLift, PacketLabel.leaf]
    backgroundRaw_terminal_lift := by intro l sign ν; simp [pointEvaluation, lift, rawLift, PacketLabel.leaf]
    background_zero_prefix := fun l sign j z hz => hbackground l sign _ sign j hz
    background_zero_value := by
      intro l sign j w z hz
      exact sameSourceJets ((J.toCore hm).background_raw_identity sign j l).symm
        (pointEvaluation T _ (lift sign ⟨j.castSucc, 0⟩)) (seed.background sign j l)
        (by simpa [pointEvaluation, lift, rawLift] using (seed.background_lift sign j l).symm)
        (hbackground l sign _ sign j hz) hz w
    requested_domains := by
      intro u hu
      dsimp only
      cases hn : u.backgroundNode with
      | some l =>
        simp only [hn]
        intro _ z hz
        exact hbackground l u.sign u.label u.sign u.owner
          (T.ownerRegion_subset_domain u.sign u.owner u.region hz.1)
      | none =>
        simp only [hn]
        intro huse z hz
        exact hcovered u.sign u.label hz.2 (Or.inr ⟨u, hu, hn, rfl, rfl, huse, hz.1⟩)
          (hinput u.sign u.owner (T.ownerRegion_subset_domain u.sign u.owner u.region hz.1))
  }, rfl, rfl, fun sign α z hroom r hr => by
    obtain ⟨sign', j, hz⟩ := hroom
    obtain ⟨s, ht, hs⟩ := hretag sign α r (lift sign α) (T.input z) hr
    exact ⟨hinput sign' j hz, s, ht, hs⟩⟩

/-- Evaluate covered raw labels at the seed band lifts and a prescribed
terminal determination. The supplied raw source provides representatives at
that determination on the covered inputs.
Source: 04-calculus.tex:90–109; 03-separation.tex:106–112. -/
theorem rawEvaluation_exists_with_terminalLift_threshold (J : FlagRawJet A word array E)
    (hm : 0 < m)
    (T : PacketTest F n b R) (seed : PacketFlagEvaluation (J.toCore hm) T)
    (terminal : Bool → FlagLift F) (H : RateThreshold m) (hcov : ChartCovered J T H)
    (hready : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re)
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hretag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s) :
    ∃ raw : PacketRawEvaluation seed, raw.terminalLift = terminal ∧
      raw.coverageThreshold = H ∧
      ∀ sign α z, (∃ sign' j, z ∈ (T.geometry.room sign' j).domain) →
        ∀ r : (J.raw sign α).Representative, T.input z ∈ (J.raw sign α).domain r →
          z ∈ raw.domain sign α := by
  apply rawEvaluation_exists_with_terminalLift_eventually J hm T seed terminal H hcov _ hroom hretag
  refine (eventually_gt_atTop (T.geometry.room true ⟨0, hm⟩).start).mono ?_
  intro u hu
  simpa using hready true ⟨0, hm⟩ (u : ℂ) (T.geometry.root_ray ⟨0, hm⟩ rfl true u hu)

/-- Evaluate covered raw labels at the seed band lifts and a prescribed
terminal determination. -/
theorem rawEvaluation_exists_with_terminalLift (J : FlagRawJet A word array E) (hm : 0 < m)
    (T : PacketTest F n b R) (seed : PacketFlagEvaluation (J.toCore hm) T)
    (terminal : Bool → FlagLift F) (H : RateThreshold m) (hcov : ChartCovered J T H)
    (hready : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re)
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hretag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s) :
    ∃ raw : PacketRawEvaluation seed, raw.terminalLift = terminal := by
  obtain ⟨raw, hterminal, -, -⟩ := rawEvaluation_exists_with_terminalLift_threshold J hm T seed
    terminal H hcov hready hroom hretag
  exact ⟨raw, hterminal⟩

/-- Evaluate covered chart raws at the retained seed lifts, with the covering
threshold as the coverage threshold of the evaluation. Every room point whose input
lies in a representative's domain is in the raw domain. -/
theorem rawEvaluation_exists_threshold (J : FlagRawJet A word array E) (hm : 0 < m)
    (T : PacketTest F n b R) (seed : PacketFlagEvaluation (J.toCore hm) T)
    (H : RateThreshold m) (hcov : ChartCovered J T H)
    (hready : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re)
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hretag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s) :
    ∃ raw : PacketRawEvaluation seed, raw.coverageThreshold = H ∧
      ∀ sign α z, (∃ sign' j, z ∈ (T.geometry.room sign' j).domain) →
        ∀ r : (J.raw sign α).Representative, T.input z ∈ (J.raw sign α).domain r →
          z ∈ raw.domain sign α := by
  obtain ⟨raw, -, hthreshold, hdomain⟩ := rawEvaluation_exists_with_terminalLift_threshold J hm T
    seed (fun sign => seed.lift sign (J.toCore hm).firstBand) H hcov hready hroom hretag
  exact ⟨raw, hthreshold, hdomain⟩

/-- Evaluate covered chart raws at the retained seed lifts. -/
theorem rawEvaluation_exists (J : FlagRawJet A word array E) (hm : 0 < m)
    (T : PacketTest F n b R) (seed : PacketFlagEvaluation (J.toCore hm) T)
    (H : RateThreshold m) (hcov : ChartCovered J T H)
    (hready : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re)
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hretag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s) :
    Nonempty (PacketRawEvaluation seed) := by
  obtain ⟨raw, _⟩ := rawEvaluation_exists_with_terminalLift J hm T seed
    (fun sign => seed.lift sign (J.toCore hm).firstBand) H hcov hready hroom hretag
  exact ⟨raw⟩

end Hilbert16.OneRateLayers.PlannedFrom
