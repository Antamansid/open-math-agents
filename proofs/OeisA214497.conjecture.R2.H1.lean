import OMAReductions.R_OeisA214497_conjecture_R2
import Mathlib

/-!
Two modular tests for twin primes around a highly even midpoint.
Seeds need not be canonical. The minus test lifts a trace to a pair
of reciprocal roots, which Frobenius fixes or swaps.
-/
namespace TwinBand

def chain (m c x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 => ((chain m c x t)^2 + (m-c)) % m

theorem step {m c q : ℕ} (h : q ∣ m) (hc : c ≤ m) (x j : ℕ) :
    (chain m c x (j+1) : ZMod q) = (chain m c x j : ZMod q)^2 - c := by
  rw [chain]
  rw [(ZMod.natCast_eq_natCast_iff _ _ q).mpr ((Nat.mod_modEq _ m).of_dvd h)]
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_sub hc,(ZMod.natCast_eq_zero_iff _ _).mpr h]
  ring

theorem ord {K : Type} [Field K] (hneg : (-1:K) ≠ 1)
    {u : K} {t : ℕ} (h : u^(2^t) = -1) : orderOf u = 2^(t+1) := by
  refine Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two ?_ ?_
  · intro hd
    exact hneg (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_succ, pow_mul,h]
    norm_num

theorem trace_bound {q m t x : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hd : q ∣ m) (hm : 2 ≤ m) (ht : chain m 2 x t = 0) : 2^(t+2) ≤ q+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨hq2⟩
  let K := AlgebraicClosure (ZMod q)
  let f := algebraMap (ZMod q) K
  have hn : (-1 : K) ≠ 1 := by
    intro he
    exact (ZMod.neg_one_ne_one (n := q)) (f.injective (by simpa using he))
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply hn
    linear_combination -h
  let z := f (x : ZMod q)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (by decide : 0 < 2)
  let u := (z+s)/2
  let v := (z-s)/2
  have huv : u*v = 1 := by
    dsimp [u,v]
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero h2 h2)]
    linear_combination -hs
  have hadd : u+v = z := by
    dsimp [u,v]
    rw [← add_div,div_eq_iff h2]
    ring
  have htr (j : ℕ) : f (chain m 2 x j : ZMod q) = u^(2^j)+v^(2^j) := by
    induction j with
    | zero => simpa [chain,z] using hadd.symm
    | succ j ih =>
      rw [step hd hm,map_sub,map_pow,ih,pow_succ 2 j,pow_mul,pow_mul]
      have hp : u^(2^j)*v^(2^j)=1 := by rw [← mul_pow,huv,one_pow]
      rw [map_natCast]
      push_cast
      linear_combination 2*hp
  have hneg : u^(2^(t+1)) = -1 := by
    have hz := htr t
    rw [ht,Nat.cast_zero,map_zero] at hz
    have hp : u^(2^t)*v^(2^t)=1 := by rw [← mul_pow,huv,one_pow]
    rw [pow_succ,pow_mul]
    linear_combination -u^(2^t)*hz - hp
  have ho : orderOf u = 2^(t+2) := ord hn hneg
  have hf : u^q+v^q=u+v := by
    rw [← add_pow_char,hadd]
    unfold z
    rw [← map_pow,ZMod.pow_card]
  have hp : u^q*v^q=1 := by rw [← mul_pow,huv,one_pow]
  have split : (u^q-u)*(u^q-v)=0 := by
    linear_combination u^q*hf - hp + huv
  rcases mul_eq_zero.mp split with he | he
  · have h1 : u^(q-1)=1 := by
      apply mul_right_cancel₀ (show u ≠ 0 from left_ne_zero_of_mul (show u*v ≠ 0 by rw [huv]; exact one_ne_zero))
      rw [← pow_succ, Nat.sub_add_cancel hq.pos,one_mul]
      exact sub_eq_zero.mp he
    rw [← ho]
    exact (Nat.le_of_dvd (by omega : 0 < q-1) (orderOf_dvd_iff_pow_eq_one.mpr h1)).trans
      (by omega)
  · have h1 : u^(q+1)=1 := by rw [pow_succ,sub_eq_zero.mp he,mul_comm,huv]
    rw [← ho]
    exact Nat.le_of_dvd (by omega) (orderOf_dvd_iff_pow_eq_one.mpr h1)

theorem power_bound {q m t x : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hd : q ∣ m) (ht : chain m 0 x (t+1) + 1 = m) : 2^(t+2) ≤ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨hq2⟩
  have he (j : ℕ) : (chain m 0 x j : ZMod q) = (x : ZMod q)^(2^j) := by
    induction j with
    | zero => simp [chain]
    | succ j ih =>
      rw [step hd (Nat.zero_le _),ih,Nat.cast_zero,sub_zero,pow_succ 2 j,pow_mul]
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [← ht,Nat.cast_add,Nat.cast_one,he] at h0
  have hneg : (x : ZMod q)^(2^(t+1)) = -1 := eq_neg_of_add_eq_zero_left h0
  have ho : orderOf (x : ZMod q) = 2^(t+2) := ord ZMod.neg_one_ne_one hneg
  have hx : (x : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity)] at hneg
    exact neg_ne_zero.mpr one_ne_zero hneg.symm
  rw [← ho]
  exact Nat.le_of_dvd (by omega)
    (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx))

theorem prime_of_bound {m t : ℕ} (hm : 2 ≤ m) (hodd : m%2=1)
    (hu : m < (2^(t+2)-1)^2) (hb : ∀ q : ℕ, q.Prime → 2 < q → q ∣ m → 2^(t+2) ≤ q+1) :
    m.Prime := by
  by_contra hn
  have hq := Nat.minFac_prime (by omega : m ≠ 1)
  have he := Nat.minFac_dvd m
  have hq2 : 2 < m.minFac := by
    have := hq.two_le
    by_contra! h
    rw [show m.minFac = 2 by omega] at he
    omega
  have := hb _ hq hq2 he
  have hle : 2^(t+2)-1 ≤ m.minFac := by omega
  exact hu.not_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hn))

theorem pair {c t x y : ℕ} (hc : 4 ≤ c) (he : c%2=0) (hu : c+1 < (2^(t+2)-1)^2)
    (hx : chain (c-1) 2 x t = 0) (hy : chain (c+1) 0 y (t+1) + 1 = c+1) :
    (c-1).Prime ∧ (c+1).Prime := by
  constructor
  · apply prime_of_bound (t := t) (by omega) (by omega) (by omega)
    exact fun _ hq hq2 hd => trace_bound hq hq2 hd (by omega) hx
  · apply prime_of_bound (by omega) (by omega) hu
    intro q hq hq2 hd
    have := power_bound hq hq2 hd hy
    omega

theorem band (n lo hi c : ℕ) (hl : lo ≤ n) (hu : n ≤ hi)
    (hd : 2^hi ∣ c) (hb : c ≤ 6^lo)
    (hp : (c-1).Prime ∧ (c+1).Prime) :
    ∃ m : ℕ, 2^n ∣ m ∧ m ≤ 6^n ∧ (m-1).Prime ∧ (m+1).Prime :=
  ⟨c,(Nat.pow_dvd_pow _ hu).trans hd,hb.trans (Nat.pow_le_pow_right (by decide) hl),hp⟩

-- The bands through 505 are from @nixhound, LTS note 969973.
-- The seeds for both tests were recomputed independently.
theorem band6 (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 6) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 3 6 (3 * 2^6) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 4)
    (x := 110)
    (y := 125)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band11 (n : ℕ) (hl : 7 ≤ n) (hu : n ≤ 11) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 7 11 (99 * 2^11) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 9)
    (x := 83971)
    (y := 38649)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band18 (n : ℕ) (hl : 12 ≤ n) (hu : n ≤ 18) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 12 18 (3 * 2^18) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 16)
    (x := 110)
    (y := 125)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band40 (n : ℕ) (hl : 19 ≤ n) (hu : n ≤ 40) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 19 40 (267 * 2^40) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 38)
    (x := 107609086826970)
    (y := 94946698119063)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band80 (n : ℕ) (hl : 41 ≤ n) (hu : n ≤ 80) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 41 80 (213 * 2^80) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 78)
    (x := 188806294846630794239869723)
    (y := 190496932848107358107680734)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band192 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 192) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 81 192 (8337 * 2^192) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 190)
    (x := 11084222765406535656598655691715628824814977576803995955937779)
    (y := 29147031072277165312273372482123104594234626473889584816397296)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band325 (n : ℕ) (hl : 193 ≤ n) (hu : n ≤ 325) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 193 325 (4339128374647919459542158606346804478375267675601 * 2^325) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 323)
    (x := 276414105522194449740790824543338513513140491544348754313476488493787066318502686761818417024496554605705540453699823486164517348856049867140439359)
    (y := 272290628921714286885651940508420649493780917218688835924524033596199736177396122704692830734580516244054928497835247247085330921882022220084316774)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band505 (n : ℕ) (hl : 326 ≤ n) (hu : n ≤ 505) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 326 505 (1196461903418623284472111439423837481616822810129434467361 * 2^505) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 503)
    (x := 71994854025023835007491150478419710043337227034121266834373837170749082423187515296965930609991407532956234359652536033084201844165559864950301159690943970895368417605385676333055081022029646608261260777569119)
    (y := 9875350508975365764075850875731291386687949178172628219204097470390509764897852713238609913988845768953207367921411887205835111018023669757482023941732980515079840368952143234988473682482619347824632048324847)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band1200 (n : ℕ) (hl : 506 ≤ n) (hu : n ≤ 1200) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 506 1200 (724545 * 2^1200) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 1198)
    (x := 574856908528396929188241209984432552004263333559499659745864780424570421009882236350248795097161372203934246949520238221540460802620150308497627586247537068527262817191222964696366454426103708724932399374159389238852989974510163457691795957311408655930099869038875955647548573594734076819318003302059697110700359053293066786163563396337690307762823695791089894589974)
    (y := 8133332951129120882303127314730462038746395827291447099933854210774382103840971314946735275722656095600911318069252888067424933562457874472180308671932150814345267579813939891552026239692234589173404611021907704052489145975290318977913760562203728606567651912418734201715202070524147718318992946512896549872237584379990117501895213890529852300072197994039052776680417)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band2100 (n : ℕ) (hl : 1201 ≤ n) (hu : n ≤ 2100) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 1201 2100 (191823 * 2^2100) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 2098)
    (x := 2363031130103587411626713447978076998661423580760750691437521703540805724023054713562756435466422174972780288782063048855835397352231299698689479839864958403734333556994658682819197408393092658559108406720051041555174166984260790417198061192935445147334082065025757293196146987620665609813693750040126986491442292080246789604054895299848276033704376193499968527396447609858214365600344041363582736251602139992805773834336019077567159096494731100862861885034754705892628588520619302557874541864991842264682821878866014993393587168223669560905820421979068391178123477265520621758908932949712697876418122659939123472481688706479387815554097)
    (y := 17039401051652208268219837352208171606609668502071321336479424847984617006356429204080770445500066252386582300665327085081775133714433735101615430409205801266931378870130381501179744117286462790308218648418594154369518089321582749520601113214724959585217321437253953845370581389058812670767998351502051633930774195088621105995836872453087015935489487607962622760477556898453110098354088077389274130334795107202986207427582765129936293887881008672049553590581511852473319139977514461246393050524119127456979689248265397486214785582586476293518013585160000618518098507166702250024086590322521737016872940244506271705295595702444540111493717)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem band4096 (n : ℕ) (hl : 2101 ≤ n) (hu : n ≤ 4096) :
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime := by
  apply band n 2101 4096 (2130693 * 2^4096) hl hu (by decide +kernel)
    (by decide +kernel)
  exact pair (t := 4094)
    (x := 126529245388883732967519487495998803402577550389170093531445287722830753286926465472480277507740056218406798216450518550849884748110336023867141235188320922276480769664122399294921974371028171072038367506966930097065022799288088317574943566004201286463331446005613254966495552707725309250939922695998103898008252489017125577958228089460898140439961442452132593263790655875285914048890604468140479050824294296089859038275020843340300312475984628329508269502589588862823382260837681549814991672329372855131920945487998762665666836517315387989125958127937118491097833279851513192684437562117275030773488608145465118749340435645447499184752018163034357398937728888871054606349542218565704277997578530336823702959423836891892745270108060427835061948843837752634450421499802975977203202071228405341190871171668538146451350582656724889662683287579992178060133542499423825342036349480695946422422655007470022345215226066601825575211020339001032007140646150747667079375971372341664762638989297336037253972440296207756305299564370777819037168465586927984612860554846811672867410250854602081008316878684134504764554151440942496971084744871455662955407265622687137942955155296442809647698299130305287961588369602829364064635508976333572706871993813274)
    (y := 101944458823886099409531278348738980872530872659938358071871243709615283339429137101270248384322028430375420774991266243146648950370557496799229839476352653054397335018089543690757875582568621647376756106736519394275235818668373594833946909042190325448103018614645531622155756385096958859113056441214758813012503458963811782226273241623798622897290500591091776156389893312867561482282809660474534446637957607589827294890083202761900218722124970013441235485089133314737685281102430574088705043213744267431856555657774915314535867735479258439225628313145629283877234203737192515281570317091368392072480368941732032421908426014910293388586578529414689616297844697096584166621862179641487766744416078641358234731021388378096786345092286534818036519947306453147102600359232688100861689852141142629049447372375547553261998585579644219112065992162578081949002658476004602704077606933688816448804771474285291697125694011992752641339066374887086759262536684011118650166370841633539881414256101535216590050299244093564033667900048598904118082475556454128222937577073414085340459011554693998118857438096164951156011562995260369580131826603093207363193906305202075449718781947360179818277637162797963480501510103238707634835828636665516020450741528542)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem finite (n : ℕ) (hn : 0 < n) (hu : n ≤ 4096) :
    ∃ m : ℕ, 2^n ∣ m ∧ m ≤ 6^n ∧ (m-1).Prime ∧ (m+1).Prime := by
  by_cases h2 : n ≤ 2
  · exact band n 1 2 4 hn h2 (by decide) (by decide) (by decide)
  by_cases h6 : n ≤ 6
  · exact band6 n (by omega) h6
  by_cases h11 : n ≤ 11
  · exact band11 n (by omega) h11
  by_cases h18 : n ≤ 18
  · exact band18 n (by omega) h18
  by_cases h40 : n ≤ 40
  · exact band40 n (by omega) h40
  by_cases h80 : n ≤ 80
  · exact band80 n (by omega) h80
  by_cases h192 : n ≤ 192
  · exact band192 n (by omega) h192
  by_cases h325 : n ≤ 325
  · exact band325 n (by omega) h325
  by_cases h505 : n ≤ 505
  · exact band505 n (by omega) h505
  by_cases h1200 : n ≤ 1200
  · exact band1200 n (by omega) h1200
  by_cases h2100 : n ≤ 2100
  · exact band2100 n (by omega) h2100
  exact band4096 n (by omega) hu

end TwinBand

theorem OMA.solution : OMA.R_OeisA214497_conjecture_R2.H1 := TwinBand.finite
