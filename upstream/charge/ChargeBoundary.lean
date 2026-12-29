module

public import PilotBoundary

@[expose] public section

/-! A weak boundary limit for one undamped momentum in a split gap.
The external Schwartz test may vary with the distance to the boundary.
This is needed because the neighboring heat factor changes at the same time.
The seminorm estimates refine PilotBoundary by making the bound continuous
in the test. -/
open MeasureTheory Set Filter Topology Metric
open scoped Real
noncomputable section
namespace SpinGap.Pilot.ChargeBoundary
open Residual Boundary SchwartzIntegral
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {L : Form P} {S : Set P}

/-- The constant in the product estimate depends continuously on the test. -/
lemma varying_product (hl : Nonpositive S L) (k j : ℕ) :
    ∃ B : SchwartzMap P ℂ → ℝ, Continuous B ∧ ∀ f, 0 ≤ B f ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ p ∈ thickening (1/2 : ℝ) S,
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ j (fun q => delta L s q * f q) p‖ ≤ s * B f := by
  choose M hM h using delta_jet hl
  refine ⟨fun f => ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * M i * cost f k (j-i),
    ?_,fun f => ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity)
      (hM i)) (cost_nn _ _ _)),?_⟩⟩
  · exact continuous_finsetSum _ fun _ _ =>
      continuous_const.mul ((sn_cont _ _).add (sn_cont _ _))
  intro s hs p hp
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (delta_smooth L s)
    f.smooth' p (n := j) (mod_cast le_top)) (by positivity)).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h i s hs p hp) (Nat.cast_nonneg (α := ℝ) (j.choose i)))
    (norm_nonneg (iteratedFDeriv ℝ (j-i) f p))) (pow_nonneg (norm_nonneg p) k)
  apply ht.trans
  have hp' : 0 ≤ s * ((j.choose i : ℝ) * M i) :=
    mul_nonneg hs.1.le (mul_nonneg (by positivity) (hM i))
  have hb := mul_le_mul_of_nonneg_left (cost_le f k (j-i) p) hp'
  linarith only [hb]

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

def difference (S : Set P) (L : Form P) (s : ℝ) (f : SchwartzMap P ℂ) (p : P) : ℂ :=
  Residual.cutoff S zero_lt_one p • (delta L s p * f p)

lemma varying_jet (hl : Nonpositive S L) (k j : ℕ) :
    ∃ B : SchwartzMap P ℂ → ℝ, Continuous B ∧ ∀ f, 0 ≤ B f ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ p,
      ‖p‖^k * ‖iteratedFDeriv ℝ j (difference S L s f) p‖ ≤ s * B f := by
  choose B hc hb using varying_product hl k
  let M (f : SchwartzMap P ℂ) := ∑ i ∈ Finset.range (j+1), B i f
  have hm (f) : 0 ≤ M f := Finset.sum_nonneg fun i _ => (hb i f).1
  obtain ⟨C,hC,h⟩ := Residual.cutoff_product (P := P) zero_lt_one j
  refine ⟨fun f => C * M f,continuous_const.mul
    (continuous_finsetSum _ (fun i _ => hc i)),fun f => ⟨mul_nonneg hC (hm f),?_⟩⟩
  intro s hs p
  rw [mul_left_comm]
  apply h S _ ((delta_smooth L s).mul f.smooth') k _ (mul_nonneg hs.1.le (hm f)) _ p
  intro i hi q hq
  exact ((hb i f).2 s hs q hq).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun a => B a f) (fun a _ => (hb a f).1)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) hs.1.le)

def remainder (hl : Nonpositive S L) (f : SchwartzMap P ℂ) (s : ℝ) : SchwartzMap P ℂ :=
  if hs : s ∈ Ioc (0:ℝ) 1 then
    { toFun := difference S L s f
      smooth' := (Residual.cutoff_smooth S zero_lt_one).smul ((delta_smooth L s).mul f.smooth')
      decay' := by
        intro k j
        obtain ⟨B,_,hb⟩ := varying_jet hl k j
        exact ⟨_,(hb f).2 s hs⟩ }
  else 0

lemma remainder_near (hl : Nonpositive S L) (f : SchwartzMap P ℂ) {s : ℝ}
    (hs : s ∈ Ioc (0:ℝ) 1) {p : P} (hp : p ∈ S) :
    ⇑(remainder hl f s + f) =ᶠ[𝓝 p] fun q => Complex.exp ((s • L) q) * f q := by
  have ht : p ∈ thickening (1/8 : ℝ) S :=
    mem_thickening_iff.mpr ⟨p,hp,by rw [dist_self]; positivity⟩
  filter_upwards [isOpen_thickening.mem_nhds ht] with q hq
  rw [add_apply,remainder,dite_eq_left hs]
  change difference S L s f q + f q = _
  rw [difference,Residual.cutoff_one zero_lt_one hq,one_smul,delta,sub_mul,one_mul,sub_add_cancel]

theorem remainder_limit (hl : Nonpositive S L) {f : ℝ → SchwartzMap P ℂ}
    {g : SchwartzMap P ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 g)) :
    Tendsto (fun s => remainder hl (f s) s) (𝓝[>] 0) (𝓝 0) := by
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨B,hc,hb⟩ := varying_jet hl k j
  have ht : Tendsto (fun s : ℝ => s * B (f s)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using! hi.mul ((hc.tendsto g).comp hf)
  have hu : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hu,ht.eventually (gt_mem_nhds hε)] with s hs hu he
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs,hu⟩
  rw [sub_zero]
  apply lt_of_le_of_lt _ he
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (mul_nonneg hs'.1.le (hb (f s)).1)
  rw [remainder,dite_eq_left hs']
  exact (hb (f s)).2 s hs'

/-- Equality of germs is sufficient even for distributions with normal derivatives. -/
theorem varying_limit (hl : Nonpositive S L) {f F : ℝ → SchwartzMap P ℂ}
    {g : SchwartzMap P ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 g))
    (hF : ∀ᶠ s in 𝓝[>] 0, ∀ p ∈ S,
      ⇑(F s) =ᶠ[𝓝 p] fun q => Complex.exp ((s • L) q) * f s q)
    (W : SchwartzMap P ℂ →L[ℂ] ℂ) (hs : Carriers.OnCompact S W) (hc : IsClosed S) :
    Tendsto (fun s => W (F s)) (𝓝[>] 0) (𝓝 (W g)) := by
  have hu : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)
  have ht := (remainder_limit hl hf).add hf
  rw [zero_add] at ht
  apply ((W.continuous.tendsto _).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin,hu,hF] with s h0 h1 he
  exact germ_eq hs hc fun _ hp =>
    (remainder_near hl (f s) ⟨h0,h1⟩ hp).trans (he _ hp).symm

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {K : H →L[ℝ] Form P}

/-- A carrier version of the weak limit. The full exponent is strictly
damped for each small positive distance. Only one part of the damping
vanishes in the limit. The other part is included in the moving test. -/
theorem integrated (μ : Measure H) [μ.IsAddHaarMeasure] (φ : SchwartzMap H ℂ)
    {A : ℝ → Form P} (ha : ∀ᶠ s in 𝓝[>] 0, A s ∈ Residual.interior S)
    (hl : Nonpositive S L) (hi : ∀ v p, (K v p).re = 0)
    {f : ℝ → SchwartzMap P ℂ} {g : SchwartzMap P ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 g))
    (he : ∀ᶠ s in 𝓝[>] 0, ∀ p ∈ S, ∀ᶠ q in 𝓝 p,
      Complex.exp (A s q) * (∫ v, φ v * Complex.exp (K v q) ∂μ) =
        Complex.exp ((s • L) q) * f s q)
    (W : SchwartzMap P ℂ →L[ℂ] ℂ) (hs : Carriers.OnCompact S W) (hc : IsClosed S) :
    Tendsto (fun s : ℝ => ∫ v, φ v * W (packet S (A s + K v)) ∂μ)
      (𝓝[>] 0) (𝓝 (W g)) := by
  classical
  let F (s : ℝ) := if hh : A s ∈ Residual.interior S then
    (translated_tests hh hi φ μ).test else 0
  have hF : ∀ᶠ s in 𝓝[>] 0, ∀ p ∈ S,
      ⇑(F s) =ᶠ[𝓝 p] fun q => Complex.exp ((s • L) q) * f s q := by
    filter_upwards [ha,he] with s h e
    intro p hp
    have ht : p ∈ thickening (1/8 : ℝ) S :=
      mem_thickening_iff.mpr ⟨p,hp,by rw [dist_self]; positivity⟩
    filter_upwards [isOpen_thickening.mem_nhds ht,e p hp] with q hq eq
    rw [← eq,show F s = _ from dite_eq_left h]
    change (∫ v, φ v • packet S (A s + K v) q ∂μ) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [packet_apply (translate_mem h hi v),Residual.cutoff_one zero_lt_one hq,
      one_smul,add_apply,Complex.exp_add,smul_eq_mul]
    ring
  apply (varying_limit hl hf hF W hs hc).congr'
  filter_upwards [ha] with s h
  simp only [F,dite_eq_left h,SchwartzIntegral.interchange,_root_.map_smul,smul_eq_mul]

end SpinGap.Pilot.ChargeBoundary
