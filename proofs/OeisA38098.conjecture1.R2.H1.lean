import OMAReductions.R_OeisA38098_conjecture1_R2

import Mathlib

/-! Prime counts at cubic endpoints.
Packed tally adapted from ResidueSieve.
Source: https://wiki.lefttosolve.com/api/lemmas/88893635ddd111d2a401 (via LTS Wiki)
Segmented odd sieve adapted from our earlier PrimeGrid certificate for A191004.
-/

namespace CubicCounts

open Finset

def stripe (d t : ℕ) :=
  (((1:ℕ) <<< (d*t))-1) / (((1:ℕ) <<< d)-1)

theorem stripe_bit (d t : ℕ) (hd : 0 < d) (i : ℕ) :
    (stripe d t).testBit i = true ↔ d ∣ i ∧ i < d*t := by
  have base : 2 ≤ 2^d := Nat.le_self_pow hd.ne' _
  have geo (j : ℕ) : stripe d j = ∑ u ∈ range j, (2^d)^u := by
    rw [Nat.geomSum_eq base,stripe,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul]
  induction t generalizing i with
  | zero => simp [geo]
  | succ t ih =>
    have he : stripe d (t+1) = 2^d * stripe d t + 1 := by
      rw [geo,geo,sum_range_succ',mul_sum,pow_zero]
      simp only [pow_succ']
    rw [he,Nat.testBit_two_pow_mul_add _ (by omega : 1 < 2^d),Nat.mul_succ]
    split_ifs with h
    · have h₁ : (1:ℕ).testBit i = true ↔ i = 0 := by
        have hx := Nat.testBit_two_pow (n:=0) (m:=i)
        rw [pow_zero] at hx
        rw [hx,decide_eq_true_eq,eq_comm]
      rw [h₁]
      exact ⟨fun e => ⟨by rw [e];exact dvd_zero _,by omega⟩,
        fun ⟨hdiv,_⟩ => by
          by_contra hn
          exact (Nat.le_of_dvd (by omega : 0 < i) hdiv).not_gt h⟩
    · refine (ih (i-d)).trans ?_
      rw [Nat.dvd_sub_iff_left (by omega : d ≤ i) (dvd_refl _)]
      omega

def lane (x i : ℕ) := (x >>> i) &&& stripe 22 50000

theorem lane_count (x i : ℕ) :
    (lane x i) % (2^22-1) = (lane x i).bitIndices.toFinset.card := by
  let L := (lane x i).bitIndices.toFinset
  have info (j : ℕ) (hj : j ∈ L) : 22 ∣ j ∧ j < 1100000 := by
    have e := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hj)
    rw [lane,Nat.testBit_and,Bool.and_eq_true] at e
    exact (stripe_bit _ _ (by decide) j).mp e.2
  have hc : L.card < 2^22-1 := by
    have hsub : L ⊆ range 1100000 := fun j hj => mem_range.mpr (info j hj).2
    have hh := card_le_card hsub
    rw [card_range] at hh
    omega
  have h : (∑ j ∈ L, 2^j) ≡ ∑ _j ∈ L, 1 [MOD 2^22-1] := by
    apply Nat.ModEq.sum
    intro j hj
    obtain ⟨u,hu⟩ := (info j hj).1
    rw [hu,pow_mul]
    simpa using (by decide : (2:ℕ)^22 ≡ 1 [MOD 2^22-1]).pow u
  have hs : ∑ j ∈ L, 2^j = lane x i := by
    unfold L
    rw [List.sum_toFinset _ Nat.bitIndices_nodup]
    exact Nat.sum_map_two_pow_bitIndices _
  rw [hs,sum_const,nsmul_eq_mul,mul_one] at h
  exact Eq.trans h (Nat.mod_eq_of_lt hc)

def tally (x : ℕ) := ∑ i ∈ range 22, lane x i % (2^22-1)

theorem tally_exact (x : ℕ) (h : x < 2 ^ 1100000) :
    tally x = ((range 1100000).filter (fun j => x.testBit j)).card := by
  let S := (range 1100000).filter (fun j => x.testBit j)
  have hm : Set.MapsTo (fun j => j%22) S (range 22) :=
    fun j _ => mem_range.mpr (Nat.mod_lt j (by decide))
  rw [card_eq_sum_card_fiberwise hm]
  unfold tally
  apply sum_congr rfl
  intro i hi
  rw [lane_count]
  have hi' := mem_range.mp hi
  have info (j : ℕ) : j ∈ (lane x i).bitIndices.toFinset ↔
      x.testBit (i+j) = true ∧ 22 ∣ j ∧ j < 1100000 := by
    rw [List.mem_toFinset,Nat.mem_bitIndices,lane,Nat.testBit_and,
      Bool.and_eq_true,Nat.testBit_shiftRight,stripe_bit _ _ (by decide)]
  apply card_bij (fun j _ => i+j)
  · intro j hj
    obtain ⟨hb,hd,hj'⟩ := (info j).mp hj
    have hu : i+j < 1100000 := by
      by_contra! hle
      have hh := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
      simp [hb] at hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hu,hb⟩,by omega⟩
  · intro j _ k _ e
    exact Nat.add_left_cancel e
  · intro j hj
    obtain ⟨hm,he⟩ := mem_filter.mp hj
    obtain ⟨hj,hb⟩ := mem_filter.mp hm
    have hu := mem_range.mp hj
    refine ⟨j-i,(info _).mpr ⟨?_,by omega,by omega⟩,by omega⟩
    rwa [show i+(j-i)=j by omega]



def small := (List.range 3164).filter (fun d => decide (3 ≤ d ∧ d % 2 = 1) &&
  if d ≤ 64 then decide d.Prime else d.gcd (Nat.factorial 64) == 1)
def offset (b d : ℕ) :=
  if b = 0 then (3*d-3)/2 else ((3*d-3)/2 + d - b%d)%d
def mark (b d : ℕ) := stripe d (1100000/d+1) <<< offset b d
def strike (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => mark b d ||| strike b ds

def bits (b j : ℕ) :=
  let mask := (1 <<< j)-1
  mask ^^^ (mask &&& strike b small)

def pc (b j : ℕ) := tally (bits b j)

lemma offset_eq {b d : ℕ} (h : b = 0 ∨ 9000 ≤ b) (hd : 3 ≤ d) (hu : d ≤ 3163)
    (ho : d%2 = 1) :
    3*d ≤ 2*(b+offset b d)+3 ∧ d ∣ 2*(b+offset b d)+3 ∧ (b=0 ∨ offset b d < d) := by
  by_cases z : b = 0
  · subst b
    have e : 2*(0+offset 0 d)+3 = 3*d := by simp [offset];omega
    exact ⟨e.ge,e.symm ▸ dvd_mul_left d 3,Or.inl rfl⟩
  have pos : 0 < d := by omega
  have lt := Nat.mod_lt b pos
  have lt' : offset b d < d := by unfold offset;rw [if_neg z]; exact Nat.mod_lt _ pos
  refine ⟨by omega,?_,Or.inr lt'⟩
  have e : (b+offset b d)%d = ((3*d-3)/2)%d := by
    unfold offset
    rw [if_neg z,Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
      Nat.add_sub_of_le (show b%d ≤ (3*d-3)/2+d by omega)]
    simp
  have m : b+offset b d ≡ (3*d-3)/2 [MOD d] := e
  have y := (m.mul_left 2).add_right 3
  rw [show 2*((3*d-3)/2)+3=3*d by omega] at y
  exact Nat.modEq_zero_iff_dvd.mp (y.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))

lemma marked {b d i : ℕ} (h : b = 0 ∨ 9000 ≤ b) (hd : 3 ≤ d) (hu : d ≤ 3163)
    (ho : d%2 = 1) (hi : i < 1100000) :
    (mark b d).testBit i = true ↔ 3*d ≤ 2*(b+i)+3 ∧ d ∣ 2*(b+i)+3 := by
  obtain ⟨hl,hm,hr⟩ := offset_eq h hd hu ho
  have hc : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
  rw [mark,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,stripe_bit _ _ (by omega)]
  constructor
  · rintro ⟨le,div,_⟩
    refine ⟨by omega,?_⟩
    rw [show 2*(b+i)+3 = 2*(b+offset b d)+3 + 2*(i-offset b d) by omega]
    exact dvd_add hm (dvd_mul_of_dvd_right div _)
  · rintro ⟨big,dv⟩
    have le : offset b d ≤ i := by
      by_contra! hlt
      rcases hr with rfl|hs
      · simp [offset] at hlt
        omega
      have sub := Nat.dvd_sub hm dv
      rw [show 2*(b+offset b d)+3 - (2*(b+i)+3) = 2*(offset b d-i) by omega] at sub
      have := Nat.le_of_dvd (by omega : 0 < offset b d-i) (hc.dvd_of_dvd_mul_left sub)
      omega
    have sub := Nat.dvd_sub dv hm
    rw [show 2*(b+i)+3 - (2*(b+offset b d)+3) = 2*(i-offset b d) by omega] at sub
    have := Nat.lt_mul_div_succ 1100000 (show 0 < d by omega)
    exact ⟨le,hc.dvd_of_dvd_mul_left sub,by omega⟩

lemma striked (b i : ℕ) (ds : List ℕ) :
    (strike b ds).testBit i = true ↔ ∃ d ∈ ds, (mark b d).testBit i = true := by
  induction ds with
  | nil => simp [strike]
  | cons d ds ih => simp [strike,Nat.testBit_or,ih]

lemma correct {b i : ℕ} (h : b = 0 ∨ 9000 ≤ b) (hi : i < 1100000)
    (ub : 2*(b+i)+3 ≤ 10000002) :
    (strike b small).testBit i = false ↔ Nat.Prime (2*(b+i)+3) := by
  rw [← Bool.not_eq_true,striked]
  constructor
  · intro hn
    by_contra hp
    let d := (2*(b+i)+3).minFac
    have pr : d.Prime := Nat.minFac_prime (by omega)
    have dvd : d ∣ 2*(b+i)+3 := Nat.minFac_dvd _
    have odd : d%2=1 := Nat.odd_iff.mp
      (Odd.of_dvd_nat (show Odd (2*(b+i)+3) from ⟨b+i+1,by omega⟩) dvd)
    have lo : 3 ≤ d := by have := pr.two_le; omega
    have sq : d^2 ≤ 2*(b+i)+3 := Nat.minFac_sq_le_self (by omega) hp
    have ht : d < 3164 := by
      by_contra! e
      have := Nat.pow_le_pow_left e 2
      omega
    apply hn
    refine ⟨d,?_,(marked h lo (by omega) odd hi).mpr ⟨by nlinarith,dvd⟩⟩
    simp only [small,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨ht,⟨lo,odd⟩,?_⟩
    split
    · exact decide_eq_true pr
    · rename_i h
      exact beq_iff_eq.mpr (pr.coprime_iff_not_dvd.mpr fun dv => h (pr.dvd_factorial.mp dv))
  · rintro hp ⟨d,hd,hit⟩
    simp only [small,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at hd
    obtain ⟨lt,⟨lo,odd⟩,_⟩ := hd
    obtain ⟨le,dv⟩ := (marked h lo (by omega) odd hi).mp hit
    rcases hp.eq_one_or_self_of_dvd _ dv with e|e <;> omega

def odds (b : ℕ) := ((range b).filter fun i => Nat.Prime (2*i+3)).card

lemma count_eq (n : ℕ) (hn : 2 ≤ n) : n.primeCounting = 1 + odds ((n-1)/2) := by
  rw [Nat.primeCounting, Nat.primeCounting',Nat.count_eq_card_filter_range]
  have two : 2 ∈ (range (n+1)).filter Nat.Prime := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  rw [← card_erase_add_one two,add_comm]
  congr 1
  symm
  apply card_bij (fun i _ => 2*i+3)
  · intro i hi
    obtain ⟨hl,pr⟩ := mem_filter.mp hi
    have := mem_range.mp hl
    exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩⟩
  · intro i _ j _ eq
    omega
  · intro t ht
    obtain ⟨ne,mem⟩ := mem_erase.mp ht
    obtain ⟨lo,pr⟩ := mem_filter.mp mem
    have := mem_range.mp lo
    have := Nat.odd_iff.mp (pr.odd_of_ne_two ne)
    have := pr.two_le
    exact ⟨(t-3)/2,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show 2*((t-3)/2)+3=t by omega]⟩,by omega⟩

lemma pc_eq {b j : ℕ} (h : b = 0 ∨ 9000 ≤ b) (hj : j ≤ 1100000)
    (hu : b+j ≤ 5000000) :
    odds (b+j) = odds b + pc b j := by
  have info (i : ℕ) : (bits b j).testBit i = true ↔ i < j ∧ Nat.Prime (2*(b+i)+3) := by
    simp only [bits,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one]
    by_cases v : i < j
    · simp [v,correct h (show i < 1100000 by omega) (by omega)]
    · simp [v]
  have bd : bits b j < 2 ^ 1100000 := by
    have he : bits b j % 2^1100000 = bits b j := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases v : i < 1100000
      · simp [v]
      · have : (bits b j).testBit i = false := Bool.eq_false_iff.mpr (fun hh => v (lt_of_lt_of_le ((info i).mp hh).1 hj))
        simp [this]
    exact he ▸ Nat.mod_lt _ (by positivity)
  have he : pc b j = ((range j).filter fun i => Nat.Prime (2*(b+i)+3)).card := by
    rw [pc,tally_exact _ bd]
    apply congrArg Finset.card
    ext i
    simp only [mem_filter,mem_range,info]
    exact ⟨fun h => h.2,fun hh => ⟨by omega,hh⟩⟩
  rw [he]
  simp only [odds,card_filter,sum_range_add]

def value (i : ℕ) : ℕ := (0x8000001000000200000040000008000001000000200000040000008000123ede40040000614f4c0020000206fc4001000100000002b3fb00020009502f9040000000e6a900010001dcd650100000004ce3000080057f6c1066840005f5e100400000019a10000400989680123ede420000003243dc044580004c4b4004000000222c0000801cb910049a6b90b640001b082903d0900081bf1010000001cb91002d900003d0900040000002d900001009502f91e600006235f713a8d803e51850c3500025c843073548015aa5104000000b964f020d38005aa5d00f300002751b0061a8000e6a900200000041a70007980000c3500010000000f3000008096100022e828481bf101e198c46f910019cea445f5e1015fdb04510000129d5044452100fa48443931000d0aac42f7b100ac788427100008d33841fd11007263c419a10005b974414641004862041000000385e040c5c1002b2b440961000206fc406f910017d784051000011148403931000bdec4027100007f444019a1000519040100000031704009610001be44005100000e4c40027100006684001000000258400051000009c4000100000014400001025e971c958a9824dd1b491634023d5c2c8d4fc822d35c489500021d5dbc8563b820dd354818ac01fe95cc7dc4e81efa4647a12001e0fe5c7671d81d2a2f472e4401c4916c6f69081b6c9046c00001a948fc68a8f819c10946563c018f1f0c62302818273a45f0e001760d9c5bfd18169ec3458fd4015e0eac560e4815274445330001471c3c50623813c05d44da4c0131304c4af7681269ae4485a0011c44dc45cc581122d74434e4010853ec40df880feb7843e80000f5577c3c2f780ec331439edc00e3498c37baa80da9a243596000d2241c337f980c9e6b43177400c1e12c2f7cc80ba12c42d90000b27abc2bb0b80ab185429dec00a3eacc2819e809cf1642662000962b5c24b6d808f97f4231840089366c218608083060420000007d05fc1e85f807735941d17c0071940c1bb52806c20a41a5e00066da9c191218061c13417d14005cd3ac169b480581144157000053793c144f3804f0ad41338c004ac54c122c68046a7e4112a00042b1dc10315803ee2740f424003b38ec0e5c88037b4840d8000034547c0cac7803118140be1c002dfe8c0b1fa802b07240a6600028311c09b4980257bb4090b40022e62c0869c80206fc407d00001e17bc073db801bdd5406b2c0019bfcc062ee8017be6405b200015d85c053bd80140cf404cc400125b6c046308010c30404000000f42fc03a2f800dda94034bc000c890c02fa2800b4da402ae0000a279c026718009163402254000818ac01e8480072e4401b000006563c017c380058fd4014cc0004da4c01216800434e400fa000039edc00d658003177400b6400029dec0099880023184008000001d17c0069780017d140055c0001338c0044a8000f424003600000be1c00299800090b4001f400006b2c0016c80004cc400100000034bc000ab800022540006c000014cc0003e80000b64000200000055c0000d800001f4000040000006c000008 >>> (26*i)) % (1 <<< 26)
def num (i : ℕ) : ℕ := (0x89bc312102c25fdb0501a40a97e01676002fdb00663800db81468340076c075e8c0040402ae780023412102c03ee10004d49eb950501a4017500002b023931016760008b3000184611c407bc180815e0066380034f0000d8a240314683425fdb04025405f6b0077dc0076c00051c0001f1f2230525170d2d20207db04ca880ab9e01676002b5a004b540071d0008d0000810000489eb9520cd5c6b98415e07c467cd0e0d042c4c908a00c1a7bf0501a40edff02b5f407b800156f8039b50095e0017500036e000793000f64001bd0002b00003500002c9fc502557cc8b7b22086b0793051c2dec68b1018471059f4814ca344cc6311b050411520ef12836c1b0c855c2dafe0a66e825ca3088f2c1ef0606f870190bc059c70140690474800fcab037c240c41b02ae780955c02057806f82017d94051200111ec0395b00be6c02726007f600198e00511c00fd400308c0091e001acc004cd000d3c00234000594000d20001c8000360000580000628551c9f3fe274b549b1c9264520971012542c0931312446388f272234d9c8b468225844878002167bc83c81207ce4802061f94e47c88c1eb1cc790831dd2c07594f1cf7f4722bf1c1fe06ed771b4c906b9241a7f10685fe19b3506540418ecf06227e1829885f26b176b045c36816b0445951415f89c567b61545b453b3114945c50fa013e8484e4f91340d04bb1b129b20492a811fa6046ae7115c78443f010c2d841daa102c383f8640f98103d42b0f0a883b0cb0e7dcc38e4c0df43c36c330d6e3834b480cec6432b2f0c6cf430bb00bf1302ed080b78182cf430b02a02b2450a8ffc296270a20fc27ab209b4dc25fdb094b60245e108e4c422c8a0880c4213f4081f6c1fc1f07c1dc1e4f40766801cea4070f001b8da06b8bc1a3be06658018f4306155417b8d05c79c16887057c0c155d70532f8143e304ed54132a204a95812224046864112190428f01029f03ec340f3a203b1500e55a0379700d7870343300ca57030fdc0bda302ddbc0b17402ae780a5cd02807c09a9f0254e408fff022b2c085be02036007c1a01de14072ec01b9fc06a12019738061c6017710059d80158880525f013b4c04b57011fac044af0105f403e5300ed880388f00d6c80330400c17802dd600ad6802903009af0024910089a8020650079b401c8c006b080190d005dac015cb005128012d500460c01029003ba400db800327000b91002a4c0099c0022cc007e4001c74006610016c4005120011ec003ef000dc8002fd000a40002340007700019000051c0010d000364000a8000204000610001100002f0000780001200002400004 >>> (22*i)) % (1 <<< 22)
def edge (i : ℕ) : ℕ := (0x21a2657f8689e1e3671650da92756327396ff3254cb353634e464618fbbd9378bf0c065b28900883c801932c04520909171000000 >>> (22*i)) % (1 <<< 22)
def top (k : ℕ) : ℕ := ([1,1,1,215,56,25,14,10,7,5,5,4,3,3,3,2,2,2,2,2,2,2,2,2,1,1] : List ℕ).getD k 0
def ix (k n : ℕ) : ℕ := ([0,0,0,0,214,269,293,306,315,321,325,329,332,334,336,338,339,340,341,342,343,344,345,346,347,347] : List ℕ).getD k 0 + (n-2)

def test (s : ℕ) : Bool :=
  let b := 1000000*s
  let c := edge s
  c + pc b 1000000 == edge (s+1) &&
    (List.range 347).all (fun i =>
      let y := (value i - 1)/2
      if b < y ∧ y ≤ b+1000000 then
        1 + (c + pc b (y-b)) == num i
      else true)


def layoutAt (k : ℕ) : Bool :=
  decide (10000000 < (top k+1)^k) &&
    (List.range (top k+1)).all (fun n => decide (2 ≤ n →
      ix k n < 347 ∧ value (ix k n) = n^k ∧
      (n < top k → num (ix k (n+1)) * n^k < num (ix k n) * (n+1)^k)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem layout : (List.range 26).all (fun k => if 3 ≤ k then layoutAt k else true) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem test0 : test 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem test1 : test 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem test2 : test 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem test3 : test 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem test4 : test 4 = true := by decide +kernel

theorem checked (s : ℕ) (hs : s < 5) : test s = true := by
  interval_cases s
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4


lemma edge_eq (cert : ∀ s < 5, test s = true) (s : ℕ) (hs : s ≤ 5) :
    odds (1000000*s) = edge s := by
  induction s with
  | zero => simp [odds,edge]
  | succ s ih =>
    have t := cert s hs
    simp only [test,Bool.and_eq_true,beq_iff_eq] at t
    have hb : 1000000*s = 0 ∨ 9000 ≤ 1000000*s := by omega
    rw [Nat.mul_succ,pc_eq hb (by decide : 1000000 ≤ 1100000) (by omega),ih (by omega)]
    exact t.1

theorem index_eq (cert : ∀ s < 5, test s = true) {i x : ℕ} (hi : i < 347)
    (ex : value i = x) (hx : 3 ≤ x) (hu : x ≤ 10000000) :
    Nat.primeCounting x = num i := by
  let y := (x-1)/2
  let s := (y-1)/1000000
  let b := 1000000*s
  have hs : s < 5 := by unfold s y;omega
  have hb : b = 0 ∨ 9000 ≤ b := by unfold b;omega
  have lo : b < y := by unfold b s y;omega
  have up : y ≤ b+1000000 := by unfold b s y;omega
  have t := cert s hs
  simp only [test,Bool.and_eq_true,beq_iff_eq] at t
  have w := List.all_eq_true.mp t.2 i (List.mem_range.mpr hi)
  rw [ex,if_pos (show b < y ∧ y ≤ b+1000000 from ⟨lo,up⟩),beq_iff_eq] at w
  rw [count_eq x (by omega)]
  change 1 + odds y = _
  have limb : odds y = odds b + pc b (y-b) := by
    have q := pc_eq (j:=y-b) hb (by omega) (by unfold y at *;omega)
    rwa [Nat.add_sub_of_le lo.le] at q
  rw [limb,show odds b = edge s from edge_eq cert s hs.le]
  exact w

theorem comparison (cert : ∀ s < 5, test s = true)
    (k n : ℕ) (hk : 2 < k) (hn : 2 ≤ n) (hu : (n+1)^k ≤ 10000000) :
    (Nat.primeCounting ((n + 1) ^ k) : ℚ) / ((n + 1) ^ k : ℚ) <
    (Nat.primeCounting (n ^ k) : ℚ) / (n ^ k : ℚ) := by
  have kl : k < 26 := by
    by_contra! h
    have a := (Nat.pow_le_pow_right (by omega : 0 < n+1) h).trans hu
    have c := (Nat.pow_le_pow_left (by omega : 2 ≤ n+1) 26).trans a
    norm_num at c
  have l := List.all_eq_true.mp layout k (List.mem_range.mpr kl)
  rw [if_pos (show 3 ≤ k from hk)] at l
  simp only [layoutAt,Bool.and_eq_true,decide_eq_true_eq] at l
  have less : n < top k := by
    by_contra! h
    exact l.1.not_ge ((Nat.pow_le_pow_left (show top k+1 ≤ n+1 by omega) k).trans hu)
  have f := of_decide_eq_true (List.all_eq_true.mp l.2 n (List.mem_range.mpr (by omega)))
  have g := of_decide_eq_true (List.all_eq_true.mp l.2 (n+1) (List.mem_range.mpr (by omega)))
  obtain ⟨a,b,c⟩ := f hn
  obtain ⟨d,e,_⟩ := g (by omega)
  have lb : 3 ≤ n^k := by
    have := (Nat.pow_le_pow_left hn 3).trans (Nat.pow_le_pow_right (by omega : 0 < n) hk)
    omega
  have lr := Nat.pow_le_pow_left (Nat.le_succ n) k
  rw [index_eq cert d e (lb.trans lr) hu,index_eq cert a b lb (lr.trans hu)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast c less

theorem initial (k n : ℕ) (hk : 2 < k) (hn : 2 ≤ n) (hu : (n+1)^k ≤ 10000000) :
    (Nat.primeCounting ((n + 1) ^ k) : ℚ) / ((n + 1) ^ k : ℚ) <
    (Nat.primeCounting (n ^ k) : ℚ) / (n ^ k : ℚ) := comparison checked k n hk hn hu

end CubicCounts

theorem OMA.solution : OMA.R_OeisA38098_conjecture1_R2.H1 := CubicCounts.initial
