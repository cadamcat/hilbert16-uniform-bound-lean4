import Hilbert16.CleanRoom.AffineRetype
/-! # The list reply of an affine change

A family of the new point pushes to a family of the old point, with the pushed seeds. The old reply on the pushed
family pulls back: the evaluations and bounds are pulled along the affine change and read on the given family with the
round-trip tests (`AffineRetype`), the truncations are those of the pulled requests, the label growth is the pulled
growth of the pushed requests, a safe column of the pushed family stays safe for the pulled bounds, and the cutoff
sources and the cutoff factors pass, with the constant of the factors raised by the logarithm of the coefficient bound
of the pulled words. The given family is the family with the round-trip tests, so the reply holds on the given family.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429,1077–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private Hilbert16.OrdinaryPacketPackages.pull_numerical_bounds
  from Hilbert16.OrdinaryPacketPackages.Pending.AffineSourceLoss

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

/-! ### Pulled list requests and truncations -/

/-- The pulled list request: the controls and every item pulled back. -/
def pullList {v : ℕ} (W : ListRequest m n k v b) : ListRequest m n k v c :=
  ⟨pullRequest b c L W.controls, fun e => pullRequest b c L (W.items e)⟩

/-- A truncation of a tree read on its affine change, which has the same children. -/
def affineTruncation {Tr : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (T : PrefixTruncation Tr sign j α M) : PrefixTruncation (affineTree b c L Tr) sign j α M :=
  ⟨T.cutoff, T.deeper, T.terms, T.exact_terms⟩

/-- The truncations of a request read on the affine change of a core. -/
def affineCuts {K : PacketCore Tag F n b} {W : PacketRequest m n k b} (X : WorkingCuts K W) :
    WorkingCuts (affineCore b c L K) (pullRequest b c L W) where
  truncation t ht := affineTruncation L (X.truncation t ht)
  truncation_terms := X.truncation_terms
  child_use := X.child_use
  backgroundTruncation l sign j t ht matchAt := affineTruncation L (X.backgroundTruncation l sign j t ht matchAt)
  backgroundTruncation_terms := X.backgroundTruncation_terms
  background_child_use := X.background_child_use

/-! ### Losses, column growth and label growth pulled back -/

theorem lossBounds_mono {d : ℕ} {p : Space d} {R : PacketRequest m d k p} {ι : Type} {K : PacketCore Tag F d p}
    {T : ControlledPacketTests F p R ι} {E : ∀ i, PacketEvaluation K (T.test i)}
    {B : UniformPacketBounds T E} {D : FixedSourceLossData T E B} {ε M : ℝ}
    {H H' : RateThreshold m} (h : NumericalSourceLossBounds T E B D ε M H)
    (fields : ∀ e ∈ H.comparisons, e ∈ H'.comparisons) : NumericalSourceLossBounds T E B D ε M H' := by
  have ready (i u) (h : H'.Ready (T.test i).path u) : H.Ready (T.test i).path u :=
    fun e he => h e (fields e he)
  exact
    { cost_large := fun src z hz hr => h.cost_large src z hz (ready _ _ hr)
      cutoff_raw_loss := fun src hn sign α word hw z hz hr dem dom =>
        h.cutoff_raw_loss src hn sign α word hw z hz (ready _ _ hr) dem dom
      cutoff_background_raw_loss := fun src hn sign j α l hl word hw z hz hr dem dom =>
        h.cutoff_background_raw_loss src hn sign j α l hl word hw z hz (ready _ _ hr) dem dom
      cutoff_background_loss := fun src hn l word hw z hz hr =>
        h.cutoff_background_loss src hn l word hw z hz (ready _ _ hr)
      cutoff_rule_loss := fun src q j hq hd hl cos hc hs word hw z hz hr =>
        h.cutoff_rule_loss src q j hq hd hl cos hc hs word hw z hz (ready _ _ hr)
      cutoff_normalization_loss := fun src hn r hr band word hw z hz hready =>
        h.cutoff_normalization_loss src hn r hr band word hw z hz (ready _ _ hready)
      cutoff_scale_loss := fun src hn sign j l hjl z hz hready dom =>
        h.cutoff_scale_loss src hn sign j l hjl z hz (ready _ _ hready) dom
      join_normalization_loss := fun src j hj r hr band word hw z hz hready hn =>
        h.join_normalization_loss src j hj r hr band word hw z hz (ready _ _ hready) hn
      later_join_normalization_loss := fun src j hj r hr band word hw z hz hready hn =>
        h.later_join_normalization_loss src j hj r hr band word hw z hz (ready _ _ hready) hn
      join_factor_loss := fun src j hj z hz hready => h.join_factor_loss src j hj z hz (ready _ _ hready) }

section Members

variable {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F c (pullRequest b c L Q) ι}

theorem retypeLabelGrowth {S : PacketRequest m n k b} {K : PacketCore Tag F n c}
    {E : ∀ i, PacketEvaluation K ((pullControlled b c L ((pushControlled b c L A).withItems S)).test i)}
    {Lr : PacketRequest m n k c} {g : ℝ}
    (h : PacketLabelGrowth (pullControlled b c L ((pushControlled b c L A).withItems S)) E Lr g) :
    PacketLabelGrowth ((roundFamily L A).withItems (pullRequest b c L S)) E Lr g := by
  obtain ⟨H, keys, est⟩ := h
  exact ⟨H, keys, ⟨est.raw_growth, est.side_growth, est.background_raw_growth, est.background_raw_side⟩⟩

set_option maxHeartbeats 1000000 in
/-- The factors of one pulled member at an active pulled source of another, with the pulled constant. -/
theorem pull_crossLossBetween {S S' : PacketRequest m n k b} {C₁ C₂ : PacketCore Tag F n b}
    {E : ∀ i, PacketEvaluation C₁ (((pushControlled b c L A).withItems S).test i)}
    {E' : ∀ i, PacketEvaluation C₂ (((pushControlled b c L A).withItems S').test i)}
    (B : DifferentiatedPacketBounds ((pushControlled b c L A).withItems S) E)
    (B' : DifferentiatedPacketBounds ((pushControlled b c L A).withItems S') E')
    (src : PacketSourceIndex (retypeBounds (b := b) (c := c) (A := A) (S := S')
      (E := fun i => pullEvaluation b c L (E' i)) L (pullBounds b c L B')).toUniformPacketBounds)
    {H : RateThreshold m} {ε K K' w : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hK' : K + Real.log (coeffBound L (pullRequest b c L (Q.withItems S)).derivatives) ≤ K')
    (loss : CrossLossBetween B B' (oldIndex b c L
      (retypeSource (b := b) (c := c) (A := A) (S := S') (E := fun i => pullEvaluation b c L (E' i))
        (U := (pullBounds b c L B').toUniformPacketBounds) L src)) H ε K w) :
    CrossLossBetween (A := roundFamily L A) (S := pullRequest b c L S) (S' := pullRequest b c L S')
      (E := fun i => pullEvaluation b c L (E i)) (E' := fun i => pullEvaluation b c L (E' i))
      (retypeBounds (b := b) (c := c) (A := A) (S := S) (E := fun i => pullEvaluation b c L (E i)) L
        (pullBounds b c L B))
      (retypeBounds (b := b) (c := c) (A := A) (S := S') (E := fun i => pullEvaluation b c L (E' i)) L
        (pullBounds b c L B')) src H ε K' w := by
  let src₀ := retypeSource (b := b) (c := c) (A := A) (S := S') (E := fun i => pullEvaluation b c L (E' i))
    (U := (pullBounds b c L B').toUniformPacketBounds) L src
  have delta : 0 ≤ Real.log (coeffBound L (pullRequest b c L (Q.withItems S)).derivatives) :=
    Real.log_nonneg (one_le_coeffBound L _)
  have expand : ∀ (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
      {word : List (ComplexDerivativeSlot (n + k))} (_ : word ∈ (pullRequest b c L (Q.withItems S)).derivatives)
      (z : ℂ) {a : ℝ} (_ : 0 ≤ a + K),
      (∀ σ : Fin word.length → ComplexDerivativeSlot (n + k), wordCoeff L word (List.ofFn σ) ≠ 0 →
        logPlusNorm (J (List.ofFn σ) z) ≤ a + K) → logPlusNorm (expandJet L J word z) ≤ a + K' := by
    intro J word hw z a ha hJ
    exact (logPlusNorm_expandJet_le_loss' L J hw z ha hJ).trans (by linarith)
  constructor
  · intro hn z hz ready
    have hb := loss.1 ((oldIndex_joinIndex b c L src₀).symm.trans hn) z (oldIndex_active b c L src₀ hz) ready
    have cost := src₀.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
      (PacketSourceIndex.ready_of_mem_active hz) hz.2
    have nonneg : 0 ≤ ε * src₀.term.cost z + K := add_nonneg (mul_nonneg hε cost.le) hK
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign α dem word hw dom
      exact expand ((E src.member).raw sign α).jet hw z nonneg fun σ hσ =>
        hb.1 sign α dem _ (mem_derivatives_of_pull b c L hw hσ) dom
    · intro sign j α l requested word hw dem dom
      exact expand ((E src.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet hw z nonneg fun σ hσ =>
        hb.2.1 sign j α l requested _ (mem_derivatives_of_pull b c L hw hσ) dem dom
    · intro l word hw
      exact expand ((E src.member).background src.sign src.band l).jet hw z nonneg fun σ hσ =>
        hb.2.2.1 l _ (mem_derivatives_of_pull b c L hw hσ)
    · intro r hr band word hw
      exact expand (B.normalization src.member src.sign r hr).jet hw z nonneg fun σ hσ =>
        hb.2.2.2 r hr band _ (mem_derivatives_of_pull b c L hw hσ)
  · intro j hj z hz ready
    let old := oldIndex b c L src₀
    have hb := loss.2 j ((oldIndex_joinIndex b c L src₀).symm.trans hj) z (oldIndex_active b c L src₀ hz) ready
    refine ⟨?_, ?_, ?_⟩
    · intro r hr band word hw hzroom
      have hw' : word ∈ pullWords L (Q.withItems S).derivatives := hw
      have nonneg := (logPlusNorm_nonneg _).trans (hb.1 r hr band _
        (((mem_pullWords L).mp hw').2 (expandSet_nonempty L word).choose_spec) hzroom)
      exact expand (B.normalization src.member src.sign r hr).jet hw z nonneg fun σ hσ =>
        hb.1 r hr band _ (mem_derivatives_of_pull b c L hw hσ) hzroom
    · intro r hr band word hw hzroom
      have hw' : word ∈ pullWords L (Q.withItems S).derivatives := hw
      have nonneg := (logPlusNorm_nonneg _).trans (hb.2.1 r hr band _
        (((mem_pullWords L).mp hw').2 (expandSet_nonempty L word).choose_spec) hzroom)
      exact expand (B.normalization src.member src.sign r hr).jet hw z nonneg fun σ hσ =>
        hb.2.1 r hr band _ (mem_derivatives_of_pull b c L hw hσ) hzroom
    · have hstart := (PacketSourceIndex.mem_room_of_mem_active hz).1
      have hlog := ((pushControlled b c L A).test old.member).geometry.reference_positive old.sign old.band j z.re
        hstart
      have hrate := (((pushControlled b c L A).test old.member).geometry.real_rate_bounds old.sign old.band j z.re
        hstart).1
      have rate := lt_of_lt_of_le
        (div_pos (lt_trans zero_lt_one hlog) ((pushControlled b c L A).test old.member).geometry.constant_positive)
        hrate
      have nonneg : 0 ≤ ε * ((pushControlled b c L A).test old.member).path.joinCost j z.re + K :=
        add_nonneg (mul_nonneg hε (div_pos (Real.exp_pos _) rate).le) hK
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign l α hjl hα word hw hzroom hzdom
        exact expand ((E src.member).raw sign ⟨l.castSucc, α⟩).jet hw z nonneg fun σ hσ =>
          hb.2.2.1 sign l α hjl hα _ (mem_derivatives_of_pull b c L hw hσ) hzroom hzdom
      · intro sign l α l' hjl hl word hw hzroom hdemand hzdom
        exact expand ((E src.member).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet hw z nonneg fun σ hσ =>
          hb.2.2.2.1 sign l α l' hjl hl _ (mem_derivatives_of_pull b c L hw hσ) hzroom hdemand hzdom
      · intro sign l l' hjl word hw hzroom
        exact expand ((E src.member).background sign l l').jet hw z nonneg fun σ hσ =>
          hb.2.2.2.2.1 sign l l' hjl _ (mem_derivatives_of_pull b c L hw hσ) hzroom
      · intro sign l l' hjl hll hzroom
        exact (hb.2.2.2.2.2 sign l l' hjl hll hzroom).trans (add_le_add (le_of_eq rfl) (by linarith))

end Members

/-! ### Cutoff factors pulled back -/

section Factors

variable {R : PacketRequest m n k b} {ι : Type} {X : ControlledPacketTests F b R ι} {K : PacketCore Tag F n b}
  {E : ∀ i, PacketEvaluation K (X.test i)}

/-- An expanded jet of a jet bounded at a level on the old words is bounded at that level raised by the logarithm of
the coefficient bound of the pulled words. -/
theorem expand_factor_jet (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ (pullRequest b c L R).derivatives) (z : ℂ)
    {a c₀ : ℝ} (hX : 0 ≤ a + c₀) (hJ : ∀ w ∈ R.derivatives, logPlusNorm (J w z) ≤ a + c₀) :
    logPlusNorm (expandJet L J word z) ≤ a + (c₀ + Real.log (coeffBound L (pullRequest b c L R).derivatives)) :=
  logPlusNorm_expandJet_le_loss' L J hw z hX fun _ hσ => hJ _ (mem_derivatives_of_pull b c L hw hσ)

/-- The cutoff factors of old bounds at a point are cutoff factors of the pulled bounds there, with the constant raised
by the logarithm of the coefficient bound of the pulled words. -/
theorem pull_lossFactorsAt (DB : DifferentiatedPacketBounds X E) {κ c₀ : ℝ} {i : ι} {sign : Bool} {j : Fin m}
    {z : ℂ} {V : ℝ} (hX : 0 ≤ κ * V + c₀)
    (h : NumericalLossFactorsAt DB.toUniformPacketBounds DB.fixedSourceLossData κ c₀ i sign j z V) :
    NumericalLossFactorsAt (pullBounds b c L DB).toUniformPacketBounds (pullBounds b c L DB).fixedSourceLossData κ
      (c₀ + Real.log (coeffBound L (pullRequest b c L R).derivatives)) i sign j z V := by
  obtain ⟨raw, backgroundRaw, background, normalization⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign' α demand word hw hdom
    exact expand_factor_jet L ((E i).raw sign' α).jet hw z hX fun w hw' => raw sign' α demand w hw' hdom
  · intro sign' j' α l hl word hw demand hdom
    exact expand_factor_jet L ((E i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet hw z hX
      fun w hw' => backgroundRaw sign' j' α l hl w hw' demand hdom
  · intro l word hw
    exact expand_factor_jet L ((E i).background sign j l).jet hw z hX fun w hw' => background l w hw'
  · intro r hr band word hw
    exact expand_factor_jet L (DB.normalization i sign r hr).jet hw z hX
      fun w hw' => normalization r hr band w hw'

/-- The cutoff control of old bounds passes to the pulled bounds: the scales and the entering constants of a pulled
test are those of the old test, and the constant is raised by the logarithm of the coefficient bound of the pulled
words. -/
theorem pull_cutoffFactorControl (DB : DifferentiatedPacketBounds X E) {H : RateThreshold m}
    (control : CutoffFactorControl X DB H) : CutoffFactorControl (pullControlled b c L X) (pullBounds b c L DB) H := by
  obtain ⟨κ, c₀, hκ, hc, cutoff⟩ := control
  refine ⟨κ, c₀ + Real.log (coeffBound L (pullRequest b c L R).derivatives), hκ,
    add_nonneg hc (Real.log_nonneg (one_le_coeffBound L _)), fun i sign j z V below ready scales entering => ?_⟩
  have hV : 0 ≤ V :=
    (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)).trans (scales sign j j le_rfl below.1)
  exact pull_lossFactorsAt L DB (add_nonneg (mul_nonneg hκ hV) hc)
    (cutoff i sign j z V below ready scales entering)

end Factors

/-! ### Pulled own estimates -/

section Own

variable {v : ℕ} {C : PacketCore Tag F n b} {W : ListRequest m n k v b} {ι : Type}
  {A : ControlledPacketTests F c (pullRequest b c L W.controls) ι} {Ys : Fin v → FrameAtom C}

/-- The logarithms of the coefficient bounds of the pulled members, summed over the list. -/
def pulledLog (W : ListRequest m n k v b) : ℝ :=
  ∑ e, Real.log (coeffBound L (pullRequest b c L (W.member e)).derivatives)

theorem log_le_pulledLog (e : Fin v) :
    Real.log (coeffBound L (pullRequest b c L (W.member e)).derivatives) ≤ pulledLog (c := c) L W :=
  Finset.single_le_sum (f := fun e => Real.log (coeffBound L (pullRequest b c L (W.member e)).derivatives))
    (fun e _ => Real.log_nonneg (one_le_coeffBound L _)) (Finset.mem_univ e)

theorem pulledLog_nonneg : 0 ≤ pulledLog (c := c) L W :=
  Finset.sum_nonneg fun _ _ => Real.log_nonneg (one_le_coeffBound L _)

set_option maxHeartbeats 1000000 in
/-- The joint estimates of the list on the pushed family, pulled back and read on the family with the round-trip
tests. -/
def pullOwnEstimates (J : OwnEstimates W (pushControlled b c L A) Ys) :
    OwnEstimates (pullList L W) (roundFamily L A) (fun e => affineFrameAtom L (Ys e)) where
  evaluation e i := pullEvaluation b c L (J.evaluation e i)
  bounds e := retypeBounds (b := b) (c := c) L (pullBounds b c L (J.bounds e))
  threshold := withLogFloor J.threshold (logFloor (pushControlled b c L A))
  threshold_expressions := withLogFloor_expressions J.threshold_expressions
    (pushControlled b c L A).logarithm_comparisons
  bounds_ready e i u hu := by
    have core := (withLogFloor_ready hu).1
    intro comparison hc
    rcases List.mem_append.mp hc with left | right
    · exact J.bounds_ready e i u core comparison left
    · exact hu comparison (List.mem_append_right _ right)
  bounds_rates e := by
    intro comparison hc
    rcases List.mem_append.mp hc with left | right
    · exact J.bounds_rates e comparison left
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp right
      exact Or.inl ⟨j, rfl⟩
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  join_room e src j hj :=
    pull_crossJoinRoom L (J.bounds e) (J.join_room e)
      (retypeSource (b := b) (c := c) (U := (pullBounds b c L (J.bounds e)).toUniformPacketBounds) L src) j hj
  own_losses e := by
    intro ε hε
    obtain ⟨K, H, Kpos, far, loss⟩ := J.own_losses e ε hε
    let δ := Real.log (coeffBound L (pullRequest b c L (W.member e)).derivatives)
    have delta : 0 ≤ δ := Real.log_nonneg (one_le_coeffBound L _)
    refine ⟨K + δ, H, add_nonneg Kpos delta, far, ?_⟩
    have pulled := Hilbert16.OrdinaryPacketPackages.pull_numerical_bounds b c L (J.bounds e) hε Kpos
      (rfl : K + δ = K + δ) loss
    exact retypeNumerical (b := b) (c := c) L (lossBounds_mono pulled fun d hd => by
      rcases List.mem_append.mp hd with old | extra
      · exact List.mem_append_left _ (List.mem_append_left _ old)
      · exact List.mem_append_right _ extra)
  cross_losses ε hε := by
    obtain ⟨K, H, Kpos, far, loss⟩ := J.cross_losses ε hε
    refine ⟨K + pulledLog (c := c) L W, H, add_nonneg Kpos (pulledLog_nonneg L), far, fun e e' src => ?_⟩
    have atSource := pull_crossLossBetween L (J.bounds e) (J.bounds e') src hε.le Kpos
      (K' := K + pulledLog (c := c) L W) (add_le_add le_rfl (log_le_pulledLog (c := c) L (W := W) e))
      (loss e e' (oldIndex b c L
        (retypeSource (b := b) (c := c) (U := (pullBounds b c L (J.bounds e')).toUniformPacketBounds) L src)))
    have fits (comparison) (he : comparison ∈ (J.bounds e).threshold.comparisons ++
        (J.bounds e').threshold.comparisons ++ H.comparisons) :
        comparison ∈ (withLogFloor (J.bounds e).threshold
            (logFloor ((pushControlled b c L A).withItems (W.items e)))).comparisons ++
          (withLogFloor (J.bounds e').threshold
            (logFloor ((pushControlled b c L A).withItems (W.items e')))).comparisons ++ H.comparisons := by
      rcases List.mem_append.mp he with he | last
      · rcases List.mem_append.mp he with first | second
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ first))
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ second))
      · exact List.mem_append_right _ last
    exact ⟨fun hn z hz hr => atSource.1 hn z hz fun d hd => hr d (fits d hd),
      fun j hj z hz hr => atSource.2 j hj z hz fun d hd => hr d (fits d hd)⟩
  safe_columns i a starts ready := by
    obtain ⟨u, inWindow, safe⟩ := J.safe_columns i a starts (fun u hu => (withLogFloor_ready (ready u hu)).1)
    exact ⟨u, inWindow, fun e => pull_safeColumn L (J.bounds e) i u (safe e)⟩
  cutoff_sources e src :=
    (oldIndex_joinIndex b c L (retypeSource (b := b) (c := c)
      (U := (pullBounds b c L (J.bounds e)).toUniformPacketBounds) L src)).trans (J.cutoff_sources e _)
  cutoff_control e := by
    obtain ⟨κ, c₀, hκ, hc, cutoff⟩ := pull_cutoffFactorControl L (J.bounds e) (J.cutoff_control e)
    exact ⟨κ, c₀, hκ, hc, fun i sign j z V below ready scales entering =>
      cutoff i sign j z V below (withLogFloor_ready ready).1 scales entering⟩

end Own

/-! ### The reply on the given family -/

theorem flag_lift_of_heq {R : PacketRequest m n k c} {K : PacketCore Tag F n c} {T T' : PacketTest F n c R}
    (hT : T = T') {E : PacketFlagEvaluation K T} {E' : PacketFlagEvaluation K T'} (h : HEq E E') :
    E.lift = E'.lift := by
  subst hT
  cases h
  rfl

theorem flag_cutoffDomain_of_heq {R : PacketRequest m n k c} {K : PacketCore Tag F n c} {T T' : PacketTest F n c R}
    (hT : T = T') {E : PacketFlagEvaluation K T} {E' : PacketFlagEvaluation K T'} (h : HEq E E') :
    E.cutoffDomain = E'.cutoffDomain := by
  subst hT
  cases h
  rfl

theorem flag_cutoff_jet_of_heq {R : PacketRequest m n k c} {K : PacketCore Tag F n c} {T T' : PacketTest F n c R}
    (hT : T = T') {E : PacketFlagEvaluation K T} {E' : PacketFlagEvaluation K T'} (h : HEq E E') (r : K.Cutoff) :
    (E.cutoff r).jet = (E'.cutoff r).jet := by
  subst hT
  cases h
  rfl

theorem affine_sourcePath {W : PacketRequest m n k b} (T : PacketTest F n c (pullRequest b c L W)) (t : ℝ) :
    affinePacketInput k b c L (packetRealSourcePath (pullPacketTest b c L (pushPacketTest b c L T)) t) =
      packetRealSourcePath (pushPacketTest b c L T) t := by
  change affinePacketInput k b c L (Fin.append (affineOrdinaryMap c b L.symm (affineOrdinaryMap b c L
      (T.ordinary.real_reference t))) fun j => (Complex.exp (T.path.freeLog t j)).re) =
    Fin.append (affineOrdinaryMap b c L (T.ordinary.real_reference t)) fun j => (Complex.exp (T.path.freeLog t j)).re
  rw [affinePacketInput_append, affineOrdinaryMap_left_inv]

section Reply

variable {v : ℕ} {C : PacketCore Tag F n b} {W : ListRequest m n k v b} {ι : Type}
  {A : ControlledPacketTests F c (pullRequest b c L W.controls) ι} {Ys : Fin v → FrameAtom C}

end Reply

end Hilbert16.CleanRoom.AffineListed
