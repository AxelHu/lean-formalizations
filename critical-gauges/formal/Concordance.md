# Reading the proof alongside the paper

See the [guide](README.md) for hypotheses and [Routes](Routes.lean) for proof dependencies.

## From the law to a common constant

[SharpSimultaneous](SharpSimultaneous.lean) and [SharpContracting](SharpContracting.lean) are the general entries. The flags are constructed jointly in [SharpTuple](SharpTuple.lean). The usual past direction and the future transpose direction are read on opposite halves of the same tape. The two log gains differ by the change of the log absolute pairing. This supplies matching means and a comparison of sums, without identifying samples under time reversal. [SharpMatch](SharpMatch.lean) and [SharpBoth](SharpBoth.lean) identify the limiting norms on the active hull and hence the coefficient. In the word argument the interior of a finite cylinder in the support suffices. No contribution at a prescribed singleton is required.

## Matrix fluctuation and one-letter information

For the second proof in Section 20 use [PositiveFlat](PositiveFlat.lean), [SpectralRigidity](SpectralRigidity.lean) and [ActualWalk](ActualWalk.lean). For each vector u subtract an arbitrary square-integrable letter bill b. Record the centered matrix and the additive coordinate z = (sum of u) log|det| / d − b. The residual at any positive-sign time is exactly the functional of the normalized log singular values plus the central sum. The absolute determinant, not a signed logarithm, enters the lift.

The original density assumption is on positive words of the marginal support. Mapping the support of the augmented law may miss individual points. [PositiveSupport](PositiveSupport.lean) uses open cylinders and continuity to transfer polynomial vanishing. [ExcursionProducts](ExcursionProducts.lean) splits a word into primitive returns. Their normalized products lie in the support of the return law. [CentralLift](CentralLift.lean) handles any subgroup with an algebraically closed slice at central value zero. In particular it applies to the Zariski closure of the augmented semigroup. The reductive input and its limits are specified in the [guide](README.md). The original minor perturbation proof and the optional paired-word contrast proof are independent of this route.

The ordered log singular values are natural logarithms in the model. [ScalarVolume](ScalarVolume.lean) uses consecutive exterior degrees to transport them through normalization even at ties. [SignedNorm](SignedNorm.lean) gives an integrable square envelope. Neither the model nor the point cover assumes that knowing a matrix determines its information.

## Nonlinear readings

For the fixed pair, [JetTests](JetTests.lean) and [JetNonflat](JetNonflat.lean) use the gap between the smallest diagonal rate and the square of the largest. The linear terms are detected successively above the quadratic error. If every first-direction test vanishes, the gradient vanishes on the finite orbit. Applying the argument to each derivative forces all positive-order derivatives at zero to vanish.

Normalize a pullback by the sum of the norms of derivatives of orders 1 through N at zero. Inverting the linear part on a nonzero jet bounds this sum from below. The derivative of order N+1 then stays bounded on a fixed ball for large enough N. The mean value theorem gives lower-order bounds. If all tests in successively larger finite lists vanished in the limit, the three-rate argument for the limiting jets would force all the normalized derivatives to tend to zero. This contradicts the normalization. For fixed polynomial degree the derivative of order N+1 vanishes identically. Normalize a specified child and use the same Lipschitz bound on the preimage of the parent to compare oscillations. See [JetLimits](JetLimits.lean), [JetDetect](JetDetect.lean) and [JetQuantitative](JetQuantitative.lean).

The small-ball argument stops when the first matrix entry crosses a geometric scale. Rescaled functions approach nonzero linear forms along subsequences. For a probability α carried on E, a finite measure ν and positive a,b,r, assume B(y,r) is contained in B for y in E. Then

    α{y : ν(B(y,r)) > a} ≤ α{y : α(B(y,2r)) > b} + b ν(B) / a.

Integrate over the first event outside the second and reverse the order of integration. Any radius-r ball meeting the remaining set is contained in a doubled ball centered at a point of that set. Light balls for the stopped law thereby control heavy balls for an arbitrary comparison law. Iteration on the coding tree gives summable bounds at every exponent strictly below one. Disjointness of projected cylinders is unnecessary. The source of the dimension input is [ProjectionBridge](ProjectionBridge.lean). The direct carrier in [DirectGauge](DirectGauge.lean) uses the single-letter saving independently.

## Provenance

The original 55 mathematical files are unchanged. The rational example reuses 47 files from a previous proof archive and the common CriticalCosts module. The archive SHA-256 was 5c61710804b6d86b34bf13cad16bd1a7a3c02cd44abc2fe3acb9c1ac8af988f0. All required project sources are included here. The manifest records their hashes.

## Source concordance for the first 25 modules

The spectral and renewal modules are supplied directly as individual files.
See the [guide](README.md) for those later results.

Each entry below records the name, location in the grouped file and SHA-256 of the original unit,
including its own imports. These are provenance identifiers, not separate prerequisites.
We hoist imports, close each noncomputable section and keep its contents unchanged.
The earlier units are from the frozen 84-module archive with SHA-256
5a447f38c76f77da7d8089fd82f080c2fb82c1120649e73042631a3e7922167f.

## PassageFoundations.lean

~~~text
  11 earlier  BarrierKernel             a0d5bcec673379e5b3293cbe2b8527e677ae3b5ee4823d03104e6fc12cade86a
 128 earlier  PoissonSeries             418524424aa88c06f2ae79a29a0e4a70dbdeaf11fc0fe12944d75e12d4217dc1
 180 earlier  BarrierExponential        ae783ad2f26fb5176410ddbcaa24b33a82e3b28d6967e2c63351cb340c126864
 220 earlier  CorrectedWalk             bcb040644a54b5c04bb700767b620c0b30f7cfa6be0e6bec165a317feecc7bda
 287 earlier  VarianceClock             7fa0a0e1dc7882aa92da188fe10c1e7a13c99acea9c82215581d5c6370461a27
 340 earlier  ProjectiveLift            c11633729e9446928fd2257e44753e7af7f7f33c231b1ce5e895cb5ed1b9becd
 409 earlier  MomentCorrections         a0dea1fd12e68a2280a1e48f0711201401934d49e6943808db0cf240719aad22
 460 earlier  PositiveSpread            367265045632600181212437bd1f74071c7816e01ce85adbe35b13374495249c
 536 earlier  SurvivalPotential         afd4f083c8cc40cdb324f3822856ff7ef4660f4bdab09cd965a3b1c69e08ab14
~~~

## FiniteGeometry.lean

~~~text
  14 earlier  FiniteArrangement         2108b04c1f3f52850ca161e5b6c8b49ceb454dcc698dabb19691e0184845e749
  97 earlier  OrbitAvoidance            116bcec86bdfc8b8183104a64bc227f476814ff1558a70250c3fc1b696aa0d00
 151 earlier  Annulus                   fed54fa74a1ccc42a1cd6318a14963638513f15944bd548d8f9fd572ef8731f3
 203 earlier  CompactUniform            98c0827fd4d64621338f23301891bd2c8d1e433e06110a623a7adfb2af0071e1
 255 earlier  FiniteCost                82af8e3a80f12323b731625c025d2fa2ec98e96bce4046024e7907061fabb02d
 318 earlier  FormAction                0d82f7f83d87c59960ffc333613cfc5e05ef03a4bda151d6f393f6ae05bfe545
 397 earlier  VolumeInduction           e59bdf48a5bcefe70850673e746dd78ff630f8f0ac3113c2ed3d2e15547ca9bc
 464 earlier  LongitudinalNet           fe8fc8f831f56c57d8bcfd6356fceabe0f0ac933492fc79651497c7387a46ee7
 523 earlier  RankDrop                  f6c04a90366e8d12c7a4a2bafb17178bc511f4d490db9da79ef16e0f8306abe2
 563 earlier  TubeCover                 e6b23db25789919eb4a7543f47c74d828ce8a4fe89c8b4225bf8532b0fd07361
 621 earlier  CoverByForms              36071f863a3a5505775cb077d2eb59456ad5954b7091ca86e0e5d948fcce53d7
 670 earlier  AffineContent             5d6a2ab814d44ae14f17712da1f29998a390811036fdd6943c494b295c43cfa4
~~~

## BarrierEstimates.lean

~~~text
  10 earlier  BarrierPotential          d72b925a518dcdc161e95f890220248dfc523fc93edb20b8790276889cfe6600
  54 earlier  BlockVariance             d4b4e513200e4a0c03bf4e4c045bd2a835b32846dee886e8b48affd077163b12
 137 earlier  StartingHeight            571cd6b80b0bd8e795e9dce37df8d675c9f36a4d776dc8c416263e627e4cc170
 200 earlier  Occupation                b4863bc597635541932270d65ff42feed7a3a9fc09aa2d27d0893396fe067875
 291 earlier  SurvivalEstimate          7ba8e4941f3e0a57d51732b3385afe0627e7d550795e425ce4f0dcf09812ddf1
 361 earlier  PrefixCover               1e79297090845447b923c9415e62b14c8d23e74fffd0ed638ad112095139adcb
 468 earlier  MutualCover               a94a3bf7ec2e1e3f721a1f24740c1c176d04085336c0688070049d8fe2716b93
 518 earlier  SingularTransport         2025717fda922634c2225c48513f957062a30ba3f8d7981eb4057353a0a4e651
 570 earlier  LetterWalk                9f97e3535eda0579b1f18f604149eea7540def6e64f279a8efff460439688c91
 623 earlier  LetterImages              53faa194f1d99022540a495a262331a868598c62cd1db4787bd548372c715c69
 682 earlier  AffineSingular            be4901e544807ddddd308bd5b05060d419cce76193cd2b2cf16adfbc26c41412
~~~

## IndependentCoding.lean

~~~text
  13 earlier  IndependentLetter         5a8cfd01915b10bffc818c1ab2c61fe5d3585cf6d24a2c1b24a8be0c46ba6a21
  87 earlier  CodedStationary           b6d83701ceca9be7554a2c8527b3b467537231628b781e0f287a5dd6a84c420d
 141 earlier  CodedSeries               9b601770dad503d718198ad58be0b1574bf228e105174e63334df7a24f8d8fb6
 233 earlier  AffineSeries              011c26ec8cedce6eb15e8de43db17303f4a99873cb575fcf572f2fadaea30f3c
 291 earlier  ZeroContent               b3001ef2b4c66f274119682c0cdf805690baa0173b2c5a90a9eb11e30626abed
 336 earlier  CompactCarrier            bac6093c4d6f5d8d8e15e9c23011f86d2ff69c41dcc029bdb21b6fbbe4fcee43
 405 earlier  CarrierImages             11a08404f3bd6859f43c4234755fd34b0f7eb81606ea63ddb26b0940d1797fc4
~~~

## PositiveWords.lean

~~~text
   6 earlier  LetterChain               459efd7fbeab9a9e949ceb9591407e1a1666f092ba5259378718ba368f7d7a3c
  75 earlier  ProductAction             7c1e35a9c7e5ba80e8c99df84c0bb9fb6a6e776d44602e056e88d1fbb8f01434
 145 earlier  ProductLaw                25df3a4cad5b5db84850d66f93da75b8dc80ab5bc56ece3e8d100196d45b57a1
 198 earlier  FirstExit                 bfc5fb2ac0f475b68d36f109c68ec1e465ede08363263adfcf721dda960b43f3
 275 earlier  UnitBridge                b8658f91b3f17ea0c4df51934322503417acd03f1607c5dbda379be36335f8fc
 351 earlier  SpreadingWords            8f459be6f2be37e568da9262f3de001035e7d01a813d92ab20c9b0af9e41bee9
 409 earlier  ThickPosition             b8d5955cb52f357ed5c903d4be24651887d6c6e292a39ca821a53cd22896c2d4
 489 earlier  BridgePayment             703ade9e3b0dc55dea8719b3cc68de8197851c9e580c5f9733364a45da09c137
 563 earlier  SurvivalChange            e8f32f2281e848c163c14ffa15d61a6c0b35fc7fe70bf53a2fa315545f3940a2
~~~

## PersistentDirections.lean

~~~text
   7 earlier  ThinAverage               2a38903b011b3a5a26869e28ab199ae56299c7f9f19524fb10d05fc990a18b3f
  57 earlier  ChooseDirection           8111809a55bdf372bad7e8b65122795dcb000c097b1321f317e7f12ae86a9bc3
 114 earlier  NearbyDirections          8bbe89b5189e6171965febb6ee675c1f702b26b5cc7329c65c1d42f1eef6e687
 160 earlier  AllDirections             ef56bafb59e1b816d1580be82870b64ca2cc69bba3fe041167ed446fdf24008a
 218 earlier  Downside                  4cf5b6c63fa80fed2a51e47a5efdafbc29c02c8b23051241ff0edafbfda9f802
 310 earlier  HeightControl             fd2506cf817a7db2a144830ac09369f9763db855c7f7089050b6dff8e45e41f4
 369 earlier  UniformGrowth             6e90e687c7fdaff356771658346501fc26c4c7853baf549e385db08831132cfc
 432 earlier  NonpositiveRate           d63f09c833355d7225b2d32a477277064cc30a2833b5e9678749fb14754d091a
~~~

## OperatorGrowth.lean

~~~text
  10 earlier  EscapeWindow              3800da47d6c7935a0e233b0b95327b19094c084b3d79806e0340242bab88551d
  87 earlier  SustainedGrowth           3d203b48c3d71482870fbbf6600e4ee0de5e1c3886fb192ac5c0683b1cd59976
 143 earlier  Upside                    a7b69b263b7015bebad7407bf2f49888e12b6d54f1a406cf467eb44e3da08afe
 231 earlier  PositiveBlock             7c692c16969ab5ada854a29fea5bbc99daa839ab2c7d9ddc72f4b914a6475068
 308 earlier  UnboundedProducts         e79b4f9dfc20027b3fd9b08e28a3d2d0fc76a413649d7a31821fa7225392b630
 403 earlier  OperatorPassage           dc95d3bfe46d0f7154ef2996bdb8fd1ceda861605d88a607d55198e0353ecdd5
 430 earlier  AffineRepresentation      9fd74cd21f8ef3af890ba80eea29b0eb05dc6f6f7909d1180c2bc302cb4cc669
 477 earlier  ProductExponent           ac18cb07dcb6ab2897ed3812c0de5b8b1b6af4e35f02eb19d817bd9905e2094b
 568 earlier  LaplaceBlock              08878c909747d4ad08d7a78d3827231e868b499b8917cdaf090ae748e890d4a5
 609 earlier  NegativeBlock             0bb554c5357f3d3ff008c2c48036da9115572d52405793452137e597692dedca
 683 earlier  EntropyRate               3c13537dce5cd4447f395588d984d2cbf184e99b954c805c21febc6e32fbf0ff
~~~

## EllipticCase.lean

~~~text
   7 earlier  QuadraticAction           17a68295328d2d79c271c09fbe0b5f7d0b855f0b41e5624580e31b72d0c66cbc
  63 earlier  SecondMoments             85724e8548b7870311103e701535d380f78b23b4419a7270a5fd6fcf5360c8cd
 137 earlier  FixedAverage              890019ddf498672488de3c55a7b6b8c00459909bfc35b2c20fe79c8d8c93d17d
 196 earlier  HarmonicForm              c8742e5ba7a51ee37e17d5f446149fe7da2ce138923974900fbb14f51445acb1
 262 earlier  InverseBounds             5821489d39edf1d5308d0416b729af5579dc44927eeaaf02295a75268fae9e03
 341 earlier  BoundedPersistence        d0548713e896a923996c986a6c5cca4558f62ece461d3e4bcdc9d78a0f543c9e
 396 earlier  MaximumOrbit              2c6c04f37cf0204537c33446d7f5bb696daf85441f53a8d7054342816dd83579
 457 earlier  QuadraticEquations        4feb0d6de4bc914484c06077cd25d16f09aa72460375aeb795665def6263090b
 516 earlier  NoncompactPassage         afe649544bc0db89208d4f6242a2c961fbd47c80afeb5bb29d5642e66eaa5f9e
 590 earlier  UniformIsometry           dd34def5b2e46a27f8e8289c834a8ef6df987008fd4100d7fb9f2bc6abbd4977
 648 earlier  EllipticException         c6539d3c7c678ae7f96586b018f65e4823c25a66f8c212682f5d1f8bbad6749a
 701 earlier  EntropyPassage            a5c587de1848e0eb223c69354ef88b3fcb79eda1bac4bddd84af9162d864bb3e
~~~

## IntegralCarrier.lean

~~~text
  10 earlier  StoppedFamily             32b77b3eaf7cf1263f09709d96a621011aeb25d4bef27428b5a1ac8afd0a8f9c
  71 earlier  StoppedContent            b087d5ecddf1354de57c0838cd118318eae751f2ee97df71f59f4d1dee6ed418
 150 earlier  StationaryCarrier         72ff5582ae1859d58384593928f1fb93ee10312adb2df1c03113067349b40066
 216 earlier  SeriesCarrier             4d5942f4327acdaf08caf771e66122f869ef98aa3966f5ab9b6d1abce9c84ad2
 254 earlier  CriticalObservations      0904995745e442ff8ee16089bd0f2a8a46369c73c7befb973646f60c9720f8a6
~~~

## MinimalOrbit.lean

~~~text
   8 new      CoverMember               4088d091d508c8c71dcaa59e5db73ffabf28d3ec0d70ebd18283335c4e930054
  68 new      WordImages                325f5686a8df8269d14a21bec5487024cd7accab1dd88c5e8bb36e3cd4404e6b
 160 new      FiniteVisits              d73b1c469769e6bbcb90bb3f1424a77e3a1ae1127694ea7a76cad3706224db55
 216 new      TargetPosition            5ab3333e1074a82efdd0ebf107271c06e62566bc5df19fa7981ea69181e39d0b
 328 new      LeastOrbit                975a28c41f1155bf4ebd78eef8c6949498b8b86dc241cdf583f2a4677b148a5c
 398 new      LoopAction                cd57927a9166fa2ae3dcfeb44289dfc60fb9ed1e3ba89ca10e07d09d20b4e8ba
 489 new      RatioChain                25a44acc055939aac3c7d77dc6a9176411a4453d273ac85e74cbbd74717cd76a
 565 new      VectorBridge              8cd1be989b30954923b91c1c2c28d1d751bcba8cc936051b5bfbd46c6a0d3d83
~~~

## RelativeGains.lean

~~~text
   9 new      RatioPayment              40e2d1314c0bda33e2967ae012347ce0d2f03f1cbddbef21cb4e8d437847369a
  78 new      LagAverage                93ed06f62c71a73c36086aec30a339a702782e2f719674837d1eaf0ab5d1f6cb
 126 new      LoopPosition              47a31c8757efd3fe8bf99e7806c1e6fbe958b7dd885c3b729ba0e53fe3b7d13b
 195 new      LogRatios                 c0c3844a22310fce0356b32dfc02f91a1b9413065b8486a0970bf3d0c17eb01a
 265 new      RatioSurvival             f17d48e5e80bab14ec11483054171094074492ed69287c301d05f9ec1e59f2c7
 333 new      GainBudget                6d965b7be3c6ebe77c5c125745f03585cb5e53340cda060ea6cab633340d815b
 423 new      OrbitGaps                 e358b425fe703141d4022a134f751792aa0eb60c149ff16674140838b141cea2
 501 new      OrbitOscillation          7f45e21a3b37839e63125e222894e4fcc764a17b8404f5670a003126bb569520
~~~

## ReplacementDrift.lean

~~~text
  11 new      WordLaw                   438349e4996c294cdabbb2699219524e84bb4e09b3876412cb5718d5ba90e53a
  94 new      DriftPotential            7b5c32c8b1f6ff862ce00f0b89e40d1724f8b61a1a92d80e36516c0a4b2fcc56
 157 new      LetterBias                47acd6cb4714d93f1e19472b1adf07cef7afd31fe2f302c046d632272660394d
 222 new      BlockSteps                a605d624782ebfec20d34755ffc2201256dae06329198b443b452270a9b21a83
 281 new      BiasPrice                 842492f15cd1f7609a33938e1f8792f950e9a5682b7fdad42290b8021866aa38
 343 new      PositivePowers            78d54c067d86ecc247d3e4d1bd2aa607e25316a51832788e7317a81154d6da88
 394 new      DescentMoments            1054f8e2a5a5cd416508eb2dfe713c729daf1fbc5957ec7f50912530ffbec661
 476 new      TestingRays               5648fa6582e75aebf4c8b1a0891db7de900a141b858191f60f4bd1e6931ca3d5
 554 new      CheapTilt                 791b607772c5c1e867c45913813a8dcab0ae325168acb6e4ebf267e378c52d51
 642 new      OperatorFourth            ca94578370638828310bf5bdb2a53d78adaf3a7cbbeef4958141492c101393a5
 722 new      SimpleResponse            a0bb3948af514d74427ee34a5cafba1a4884851f108379a9c0a6b88a4e10905b
~~~

## TriangularProducts.lean

~~~text
   7 new      WordEnds                  c915d3ff59d83a2e37c35a35b6fab81daec4f2955a2a852293d7676ce9463504
 100 new      DyadicEnds                7914aebb847d2d124554b9d19877b7274adfd282a153f01624e84674021f68f7
 175 new      ExtensionData             f236cf28df5710e880582be008481216a680883846165dba29b8a303fa29b5da
 286 new      TriangularSplit           ca216e36d4714677e7c5c7d7a12c04ed2fd380d0022fd4f53eee927c7b22650f
 344 new      ExtensionBound            7e302be8c12b999737355ba8cfda9117aaabc7a4136b2bb2b76a5a9f9d9ddad4
 423 new      SubquotientRate           828184cdbe239f4fc8d70d32b62bd26d316b37d4807e7b576a612ad03a066dc8
 486 new      LogLoss                   94efc9c32376e032228ece0589e32d74e27602a20a55f3adff07bb16d09e3db9
 546 new      ExtensionEstimate         8d15cbfb06bbd6250996ae536ea798cee7bdfd4e4195f1a59a403a9682006d6b
 626 new      ExtensionLogs             50ca1f46004c3c43b2f36201a867b6d92fc4b9dd1515271c0559a4fb5e04641c
 686 new      ExtensionResponse         bdfa2683addacf387523a015fdf7646cd68efda5af69419456c65ceb2244b7d8
 739 new      ProductResponse           6d06dbc25d2ca4c9562554f92931e7355bd9015a0ef826494239f947ec79e912
~~~

## UpperControls.lean

~~~text
   7 new      FourthAlgebra             8c241265187c60b54e330a4e6978fbc7c41661b4a13ca0a5c42cb31f9e0936ca
  50 new      JoinedBlocks              bab7a554096655ef4502496ee3341a92ad364160ab750a5ef87c5b6849e30d58
 113 new      WordControl               209d01e968c249f717636480d5b48741018c34493fff6a88feac0b714e9cc617
 182 new      RateControl               49aec54211d15dd89927c214df14998c635451395cb1576a2150367b2cafe750
 251 new      WordAlgebra               5ce42f9d5b36020e6c8e8ca20b04bc1a974605aeca89e6fc7473786dc546a935
 337 new      FourthAll                 95dc77d62c8e17b6799f746d42f01228fb2d3ddbe87cd9c5d976f26aafb5ff12
 393 new      UpperRate                 3c2df7633be7270e614a722e482ac08278905206efcd53682367aeae047c5720
 454 new      ScalarControl             2b4c880db48643f2e3abe320ad4efe3f624bb04393fc1cdf12a5cf2bdc584074
~~~

## FirstHits.lean

~~~text
  11 new      Chronology                e1278793fd5718d7bb2b1bb706c7b48650f79ec833e68d1b9b78607683529417
  79 new      HalfProbability           0be57e9ed53663634d70dcf03a5a607426a5895b9e931e0be5bc3e84cc19eb4c
 134 new      SavingWord                9bcf85320ee85c627f46499337581c877847784fa1f80cc4062c952bf8df3187
 186 new      LiveRestart               ae2ff0235d8775c41cd03a4c4a76d28a317f1a3988263c792d0e8626398142f0
 260 new      SavingWindow              33b010358fbb2d756497a99e4ed3b30532e2a656b76cdd4a2744177b09a1f02e
 315 new      UniformHit                ce012c6c617c01d6ae5d5b88ffce1e07af70664eca98b7a2d2860a7dded6e262
 379 new      StrictRate                ed8f765aefc99e57b5419679a3a359ed72ec0dc5173fb8fca5fd0d802830e976
 433 new      WordCriterion             e4fab3add0126b0dacb0cdb2229a032991c6770b657e25e438e02a7f88003c65
 508 new      CylinderCost              08346ea622e9c417feb7052172c92cc458a222daa782d6802a8aea7752ed3b38
 573 new      SavingCarrier             3f7dc6eec1476022eef43e2e4c349ff0a6a21d8bfc950cdbc91ca8c10b5bac6d
 623 new      SavingObservations        90f1a2ceaef6238e056d046dee41201f17d685a12f36f9936648179af1793e33
~~~

## IteratedGains.lean

~~~text
   5 new      GuardedFrontier           35f19f20a45e10c49870601a9b5974acbda717310473b1a9ab8388f432602597
  76 new      Untilt                    02c3bd49ce7cc16cd344d4193e995d0d9cbf6ad47f416913bce3562afe8bc6e2
 134 new      FrontierGain              88131c71e3df24e54f3260dbe4ff6ff5d7a5d947a7c9454063369b23b446e6a3
 196 new      IteratedScale             d3ccc0a3cb0cfbed39d3cfff0da73a12535d7fb28a5cb5f67aeea6b63089b196
 249 new      HarmonicGains             caff7768218280c5c17fcbaa46775f4cbc35ea642ce090d68c01f3dba0edd856
 296 new      ModerateTimes             8f56dbe03fac3b44c8aab2677d7b276f6c43daf712416a09572dc0367e1a3b11
 359 new      DeepTrials                d6bb2caa7060822df1178828179ee3a729aa323711f77b7de9812adae48da36c
 408 new      BlockScale                25945d40fe2990e2d571125d65c66087be48124a8e9b6b5d69c5b41aa1125f10
 458 new      DeepPassage               f1cd02d1f2e3ae233dd3598cba104dea1dafcf2704a6bda472ff874062401f9b
~~~

## WordExcursions.lean

~~~text
   9 new      InitialWords              e9a48b328ba5de53ea7f792e1813a0c0b1a657d6f0dee697cb00979c626e6bf6
  71 new      RealizedExit              a8d1cb3abf04707ac54d7d2f00b3b5f92ec9b5bd98d946b1016a6c2534b6f10e
 129 new      OneSidedLaw               ac77597011530313c3684f5568909d578889281827d808048e9a805e8e4c1eed
 200 new      FiniteTrials              fc3045cb7f86cd41912f900b2953dddbeeb3e994f7e0b3a2c5446725049caf4b
 250 new      ReverseWords              ebdfe15941b438379b1823b5d49185e59f52e901a5146e9090d7b1a63e1a9244
 301 new      FourthTail                882e5736d6ba2fa0a9f5667c511adc64f6b25e2845e7441538d8e072654624d4
 360 new      CylinderDecay             fb8fd3d465f2215d3aea3840ad1f9fb6b1a19cc89c737c6b3330f852a87b3821
~~~

## ExteriorCosts.lean

~~~text
   7 new      Interpolation             5224de930489e1127b8bc12612794c866292f404db60bab000239b0295f3defd
  87 new      CoordinateVolume          21823c921241279cda5ce624bfebd46c26522d4cee69ba58ea17b824804cf0f4
 142 new      AdjacentNet               d0a8f43a7252e37e50e9043d6700a3b2399970a7d6615c6d45b03e5e87a2bc59
 204 new      AdjacentTube              3419a0549ec2eb5877dc2113d3af88d2af00ebdcd7292b0d54ba2edb872540f0
 252 new      SimultaneousCover         7bb0f90d61460d2ea230eff1c7bb45181d167618832b643a52c8e3bf81978d03
 305 new      CylinderRatios            8b9a1adf493e3aae850ab5821ed3ad48520dcb9f7f7c085656b54f30eae4f1e8
 367 new      SlowGauge                 08b004aac118294a4f7757bb7fa860caccdb6ebae0f6561e057b87b256d81031
 438 new      GaugeBalance              02a9ac6bcc9470e7ee9d11de3c42d9cf83ada21cf86341c20756d2239b435e00
~~~

## GaugedCovers.lean

~~~text
   7 new      GaugeMeasure              6fa1f757a92d29216487a66d8bac348b790e93fe0f0e72ae84b163e7dd245e3f
  48 new      PricedCover               e3237d9c71fa0520adb707a0638312e70d939075b517f48cf21fc9663157ad69
 110 new      GaugeLimit                8e2a218f38c4dcfa417824b6cbaf9db1d5b2a2817e17ae10453ab3144f648c6d
 155 new      BallCharge                ef7af5664c10b0c18bd0cfec8c610534828b5af1f574f25786e27c221b139a02
 192 new      GaugeCompact              9bf504e0183d4d81b23e92662e9fcfe10aa19f06e18fbd0b7f05ed2641aae70d
 264 new      DiameterPrice             74ff374f3c1b50e826d9ff465869b94e5b5f8946d61353a1531240dbfedd85f6
 319 new      CylinderPrice             1e8d24e4f0be14133b29696aec059fd444538bf48a667744aa96b56514426d62
~~~

## RealDimension.lean

~~~text
  11 new      PricedStop                963072ffdc3afe7b97aa3bfe8e6246e304de06f7522c5b6bafd42e0a7f0b0747
  95 new      FractionalCarrier         9c8352a153b3b85c6eb3194f9c5cb9e55e5883ae7acbeeaaaecf022c0a07cfe4
 170 new      StrictGauge               7f8f7fcf0929119aa3d7cd7934da9ea55b77823446cf0162716fba26356db7e6
 230 new      VisibleRow                57d81463cc6163d91fb125b88c70e0475cc5e5a31ce1e5f17e0ca1e9fae201fd
 304 new      VisibleRate               93e9e8e383dd4917cb4984187c4da5adacc06f7f1cce59b4bfbc5d7e7194b1ec
~~~

## VisibleLabels.lean

~~~text
  11 new      MarkedSets                f46e01969bbaa83dfb69a38c50c481ffaba14466907e58a4856a88f01777c0f4
  65 new      VisibleBudget             ad0a1fa089a4dc621d660288326a094c5fea3d4ac3bfabf703b182d66d816e29
 120 new      VisiblePrice              4676eb4ec91d19280df90473062e96e1752d356f0bcd7c306a18021c8aa60ab9
 162 new      AllFibers                 9820b35bb42b6a131217cc1e4fe314e68d5ca666609c693cd0ec956e6c6ab6a8
 237 new      JointStationarity         e753998ab41b555b75d970eb3a829c88025928a686589598daca60472671c9d1
 304 new      ObservedStopping          d44b24045a9b77a11769fd6c3b30ec4dfbd017c0ef713aaa52e2629ffed0a881
 371 new      JointBound                686ed6703404604d0166719d8d8c44be1ebd273cf1e8e223f4d5207196d16d32
 437 new      ConditionalSlice          1fbe808cac3ec4ba2112dd945d4e1efe73cff0ce639c41e13edaa3a7bdad3de2
 474 new      JointCarrier              29fae0a47755bd904a6026316d461455269b435fd04fad2dceba795c2589acf6
~~~

## AveragedSeries.lean

~~~text
   7 new      ObservedSeries            f1327a6a08d2b3705edc59645e91bad64d1b465f1416a121c1ad392ae679f685
  60 new      ObservedConclusion        1ad368028fbb99433b1ab8de29a5844713e7b01953f0324ccd7f325b711fa651
 112 new      PrependNull               d7383e7779bdc4695cb032e6c11807a545843edb3cda3cbed59462b0fdfa7d4a
 169 new      AverageLimit              7ea11c0d5460638efed1d095f756a6551d0a4ec77582adef556200d6e300f4bb
 232 new      InvariantAE               b7705f57920d76102aa239c58fa56063e33a5dc7f45f0d1159e0e13032799668
 272 new      StationaryLimit           26ec3e1259accf6e20080e9d71630fd25e26ffe9e4a2fb76571b81050a893727
 333 new      AverageConclusion         26380153ecb0672b0f1b04130e54cdb6c219e1b9c82f10afbe6b0ba6d3d2d4e2
~~~

## ObservationModuli.lean

~~~text
   7 new      GaugeIncrement            9081edd189a2749d7d53e9d2e900c1b1528d77555f9c17e36825c4e6839e6081
  98 new      GaugeSpending             de24f2d8c2ff68bafdf9e65f0023c86cb2565c3850bfa33e835454f68908ffda
 162 new      ModulusTransfer           3c1ee8fab51bea8ac048b48473b66b3e3514e31746595091710b05130a999e9f
 247 new      ModulusObservation        420dfb1eee83babeeb461c3c427d1684b644fa82b2c3190d4000927aa162b707
 324 new      SeriesObservations        3d1e2e7155c21371cf0a4e82e622ef3436d175f68b327ed3cd681528c1f0a1b6
~~~

## EuclideanVolumes.lean

~~~text
  10 new      StretchForm               2e0df027d68407f980cbadd677870f6850a5805900c743798a2ea337f5d5a890
 106 new      VolumeEvaluation          ada6d8b9ab2091a03122af3b1942b872f11f06e0b288e12ea9d6e4cfd3e06d7a
 167 new      AxialMap                  ca1d0b8e0bdb6891beca921fde2c802df572dc18585b54e3401a156422c16d66
 220 new      PrincipalNorm             15d2b12108f3ce7dd2e64069534b475e0d7a3d6fb37e5664c312e92bf9393cf9
 263 new      SpikeMap                  ee734985b68a319a8fd3b67886be77601231f75fd0d3ac07b6ce52a5695fc876
 319 new      ClippedAxes               c597115c00ed68a20fe8ee88ebc7f79be3249e38b0a10092b420bd0f9f258e93
 378 new      SingularProduct           20e8eef5c424d3027076ef7512edc61f4b91a77f99aebdb10db4e8f4d21cf158
 439 new      VolumeRate                08c5da1aa0b4889278ae9fda0ce95393460b32a2aa515a381f7d708eb305561f
 504 new      EuclideanTest             10ebc4d93bedf545fdfef9c4787584478f64d3a399165bbfda443061be9dd633
 558 new      FirstExponent             0d8137a2e59c2dea555a28d4df041a26693aef24bbe6383adb83baaeb568e314
 607 new      SingularCarrier           8ca64d0e5b0413d2b4019fe06cd0dde7f42f2633784f8eec65a42e7d03cc63ac
~~~

## SimultaneousRates.lean

~~~text
   7 new      EveryInterval             f291d2c50c5ce907a3724bf6a7665340e1e9faf7f912eeb1c266b0e674f4203e
  63 new      IntervalMoment            f91a18f8313f09fd6dbe28a4af1f58b493d88550bf1c91723119fc8d42384e4f
 115 new      SparseIntervals           61cf25ef3091e33b79c8266649111557a005e6a3a69a3ade8b362fcb52340b8f
 169 new      MovingWindow              32b6051a38b879aeda6514325940e77cdf17e9f206ed53d79ded643624043e02
 230 new      LogarithmWindow           baf22c2e68cde8d5ef7ec0ff8213b1907725881e611603f3d3e1299509b35493
 291 new      VolumeWindow              f6e6fcc56a6a953bbae8d3c5d28f819aa55360ff32da42e10b56ca2d946dda6a
 368 new      JointTest                 33b05bcaea71d7f3ff76b4fe185fa5e8e1359d576830b880ad43b6e6f17a9e12
~~~
