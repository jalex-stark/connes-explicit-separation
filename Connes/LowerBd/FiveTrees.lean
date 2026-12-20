import Connes.LowerBd.FiveBlocks

/-!
# Integer subcalculations for the five-question exclusion

Each displayed intermediate coefficient tree
is checked by kernel reduction against the columns or parity terms that
produce it. The main proof only uses the resulting equalities.
-/

namespace MIPStar.LowerBd.Five.Data
open Table

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- A leaf of a coefficient tree. -/
def tip (n : ℤ) : Table := node n empty empty empty empty empty

def g00 : Table :=
  (node 7469866153104909 empty (node (-6456388259581964) (node 0 empty (node 346614350502312
  empty empty (tip 25860671958570) empty empty) (node (-1944781393022692) empty (node
  294618002895246 (node 0 empty empty empty (tip 22316321526716) empty) empty (node 0 empty
  empty empty (tip 14947807623918) empty) (node 36336999096772 empty empty empty empty (tip
  5362756877374)) empty) empty (node 838749185568122 (node 0 empty (tip 96499376109096) empty
  empty empty) (node 339314179898558 empty empty (tip 9412529577984) empty empty) (node
  74932049974252 empty (tip 143475735526470) empty empty empty) empty (node 0 empty (tip
  85147790283102) (tip (-1625811975608)) empty empty)) empty) empty empty) empty (node
  (-2788514007362726) empty (node 1610277617136034 empty empty (node (-1763711285368) empty
  empty empty (tip (-16841352490338)) empty) (node 133900602922020 empty empty empty empty (tip
  (-31253721526954))) empty) empty (node (-1772879202823402) empty (node 1026541079433034 empty
  empty (node 3182671604804 empty empty empty empty (tip (-22022662626794))) (node 0 empty empty
  (tip (-1763688305700)) empty (tip (-23917268343894))) (node (-61018800558716) empty empty (tip
  (-3970148129680)) empty empty)) (node 0 empty (tip 449898209623652) empty (node 0 empty (tip
  84892486391616) empty empty empty) (node 0 empty (tip 109769783372598) empty empty empty))
  empty (node 250547695885270 empty (tip 293477990180208) (node 0 empty (tip 34228617452718)
  empty empty empty) empty empty)) empty) empty empty) empty empty empty)

theorem g00_eq : rect cols0 cols0 = g00 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g01 : Table :=
  (node 0 empty (node (-2196988239568474) (node 0 empty (node 888125372844581 (node 0 empty
  (node 98240179156771 (node 0 empty empty (tip 29264970480752) empty empty) empty (node
  137559676338215 empty empty empty (tip 22597411848330) empty) empty empty) (node
  134447187760433 (node 0 empty (tip 4326657028588) empty (tip 24902984723193) empty) (node
  33894855200128 empty empty empty (tip 15552784760671) empty) empty (node 27404825920930 empty
  (tip (-1299047235167)) empty empty (tip 10900738037733)) empty) empty empty) empty (node
  (-524140289553348) empty empty empty (tip (-240164062585477)) empty) empty empty) (node
  (-653807833215455) (node 0 empty (node 8568712796095 (node 0 empty (node 0 empty empty empty
  (tip 322993217497) empty) (tip 3742728727119) (tip 17166962132368) empty) empty (node
  50353141135709 empty empty empty (tip 2869092772244) empty) (node (-6359113711788) empty empty
  (tip 15298163480361) empty (tip 2313306292789)) empty) (node 0 (node 0 empty empty (node 0
  empty (tip 2565008326397) empty empty empty) (tip 16026531225939) empty) (node 0 empty empty
  empty (tip 2869123183041) empty) empty (node 19727579304673 empty empty empty empty (tip
  (-1924658310868))) empty) (node 2960639469514 (node 0 empty empty empty (node 0 empty (tip
  2765490732173) empty empty empty) empty) empty empty empty empty) empty) (node 664551648526967
  (node 0 empty empty (tip 4848861495487) (tip 4260053141459) empty) empty (node 53324999977535
  empty empty empty (tip 5456426820336) empty) (node (-73423165429890) empty empty (tip
  6805604951420) empty empty) empty) empty (node (-245886383541598) (node 0 empty (tip
  105838617194729) empty empty (tip 10885966572721)) (node 496452338164761 empty empty (tip
  1948832836024) empty (tip 6723260937380)) (node 40686496322871 empty (tip 95102657914546)
  empty empty (tip 2922476728118)) empty (node (-20248480149276) empty (tip 128124620177820)
  (tip 759278397011) empty empty)) empty) empty empty) empty (node (-1424661408316043) (node 0
  empty (node 0 (node 0 empty (node 0 empty empty empty (tip 45443486269045) empty) empty empty
  empty) empty empty empty empty) (node 0 (node 0 empty empty (node 0 empty (tip
  (-66601786499753)) empty (node 0 empty (tip (-31473395988043)) empty empty empty) empty) (node
  0 empty (node (-59483579414572) empty empty (tip 3531024841166) empty empty) (node 0 empty
  (tip (-17407370859136)) empty empty empty) empty (node 0 empty (tip (-12915093833837)) (tip
  12649170717769) empty empty)) empty) empty empty empty empty) empty empty) (node
  1973596128912701 empty empty (node 10202742424470 empty empty empty (tip (-29476131268261))
  empty) (node 41434980464789 empty empty (tip 10918378847265) empty (tip (-19551327741921)))
  empty) empty (node (-334383804636254) empty (node 1743767706310288 empty empty (node
  35077280091614 empty empty empty (tip (-881848889550)) (tip (-11958630047172))) (node 0 empty
  empty (tip (-881860379441)) empty (tip (-11201565786388))) (node (-25683985892756) empty empty
  empty (tip (-1985070205255)) empty)) (node 0 empty (node 413014216177747 empty empty empty
  empty (tip (-23160217768979))) empty (node 0 empty (tip 58970502192160) empty empty (tip
  (-16003285073684))) (node (-85517680315986) empty (tip 100186110535207) empty empty empty))
  empty (node (-148455507205095) empty (node 431153230416993 empty empty (tip (-1985088290649))
  empty empty) (node 0 empty (tip 54884932595950) empty empty empty) empty empty)) empty) empty
  empty) empty empty empty)

theorem g01_eq : rect cols0 cols1 = g01 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g02 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 (node 0 empty empty (node (-73397615716168) empty
  empty empty (tip 30795391357090) empty) empty empty) empty (node (-772049339961876) (node 0
  empty empty empty (tip 30795360818033) empty) (node 0 empty empty empty (tip 238687033287503)
  empty) empty (tip (-426701739363608)) empty) empty empty) (node (-291193472353410) (node 0
  empty (node 3615477623124 (node 0 empty empty (node 0 empty empty empty (tip (-4167173401150))
  empty) (node (-6986835657799) empty empty empty empty (tip 16892490562)) empty) empty (node
  (-7199841807202) (node 0 empty empty empty (tip (-4167176407847)) empty) (node 0 empty empty
  empty (tip 322979694760) empty) empty (tip (-10096986231101)) empty) (node (-65218834244143)
  (node 0 empty empty empty empty (tip 16893319390)) (node 0 empty empty empty empty (tip
  322999178384)) (tip (-1851419429899)) empty (tip (-14176971427267))) empty) (node 0 (node 0
  empty (node (-41288082413520) empty empty empty (tip 606581602512) empty) empty (node
  1862225926655 empty (tip (-19504103177166)) empty empty empty) empty) (node (-128194133961561)
  (node 0 empty empty empty (tip 606587014388) empty) empty empty (tip (-54175542628630)) empty)
  empty (node (-108417896019854) (node 0 empty (tip (-19504113033861)) empty empty empty) (tip
  (-87230605441808)) (node 0 empty (tip 5130014544744) empty empty empty) empty (tip
  (-31792098058114))) empty) (node (-142449054171070) (node 0 empty (node (-36627238544140)
  empty empty empty empty (tip 3986615670128)) (node 0 empty (tip (-17729849951131)) empty empty
  empty) empty (tip 8101652008483)) (node (-133457613304393) (node 0 empty empty empty empty
  (tip 3986625727377)) empty (tip (-6081350656204)) empty (tip (-30550620691375))) (node
  (-36801119624929) (node 0 empty (tip (-17729860309499)) empty empty empty) (tip
  (-45945869465384)) empty (node 0 empty (tip 2765447642527) empty empty empty) (tip
  (-21702517275086))) empty (node (-115864460310932) empty (tip (-47765908567488)) (tip
  (-1688099146441)) (node 0 empty (tip 2765531023910) empty empty empty) empty)) empty) (node
  (-128165705908836) (node 0 empty empty empty (tip (-36016317067964)) empty) empty (node 0
  empty empty empty (tip 24412521206539) empty) (tip (-171766490272089)) empty) empty (node
  (-832906352376519) (node 0 empty (tip (-6804211023575)) (node 0 empty (node (-59296556833942)
  empty empty empty (tip 1991806283880) empty) empty (node 5021612079407 empty (tip
  (-22752867813996)) empty empty empty) (node 0 empty (tip (-16772929973354)) empty (tip
  4707251766014) empty)) (node 0 empty (node (-55424491545884) empty empty (tip (-4328972))
  empty empty) (node (-12668333480003) empty (tip (-22752877327587)) empty empty empty) empty
  (node 0 empty (tip (-11977375390774)) (tip (-277147422054)) empty empty)) (node
  (-42057287857487) empty (node 0 empty empty (tip (-688904136278)) (tip 539976064742) empty)
  (node (-14579776180812) empty empty empty (tip 925290624594) empty) (node 21371498842688 empty
  empty (tip (-277176874494)) empty empty) empty)) (tip (-108155289873739)) (node 0 empty empty
  empty empty (tip 24412527419803)) empty (tip (-197140256021851))) empty) empty empty) empty
  (node (-1582746687628032) (node 0 empty (node 0 (node 0 empty empty (node 0 empty empty empty
  (tip 5021637683830) empty) (node 0 empty empty empty empty (tip 21371462671426)) empty) empty
  (node (-12500288429238) empty (node 0 empty empty empty (tip 45443367393966) empty) empty (tip
  (-76625348398841)) empty) (node (-340537320412368) empty (node 0 empty empty empty empty (tip
  45443520026848)) (tip (-2808878530161)) empty (tip (-90860055346087))) empty) (node 0 (node 0
  empty (node 0 empty empty empty (tip (-12668367982374)) empty) empty (node 0 empty (tip
  (-55424480138100)) empty empty empty) empty) (node 86981931660615 empty empty empty (tip
  (-145122891101839)) empty) empty (node (-196958423144219) empty (tip 33153142045497) (node 0
  empty (tip (-133203501303975)) empty empty empty) empty (tip (-121892898615508))) empty) (node
  0 (node 0 empty (node 0 empty empty empty empty (tip (-14579790155164))) (node 0 empty (node
  (-59296549496066) empty empty empty (tip 1991811678335) empty) empty (node 0 empty (tip
  (-22752864204701)) empty empty empty) (node 0 empty (tip (-16772926720327)) empty (tip
  4707258717230) empty)) (node 0 empty (node 0 empty empty (tip (-13824005)) empty empty) (node
  0 empty (tip (-22752873718281)) empty empty empty) empty (node 0 empty (tip (-11977376012119))
  (tip (-277157773059)) empty empty)) (node 0 empty (node 0 empty empty (tip (-688911510862))
  (tip 539982220862) empty) (node 0 empty empty empty (tip 925280768034) empty) (node 0 empty
  empty (tip (-277187225434)) empty empty) empty)) (node 56329712098610 empty empty (tip
  (-50219829722868)) empty (tip (-110983826113158))) (node 0 empty (tip 13425926752589) empty
  (node 0 empty (tip (-59483602386464)) empty empty empty) (tip (-117857358676517))) empty (node
  (-109272253667576) empty (tip (-15131200546313)) (tip (-48912420347867)) (node 0 empty (tip
  (-59483475109844)) empty empty empty) empty)) empty) (node 0 empty empty empty (tip
  (-20551609144963)) empty) empty (node (-1110092280207254) (node 0 empty (node 0 empty empty
  (node 0 empty (node 0 empty empty empty empty (tip 12649146322854)) empty (tip
  (-1135141658528)) (tip (-14965078451366))) (node 0 empty (node 0 empty empty (tip
  3530995582608) empty (tip 12649135170528)) (tip (-8359530818464)) empty (tip
  (-10377052809709))) (node 0 empty (node 0 empty empty (tip 3531032331436) empty empty) (tip
  (-8930823583624)) (tip 2786490269027) empty)) (node 0 empty (node 0 empty empty empty empty
  (tip (-44343656125131))) empty (node 0 empty (tip (-1631497310346)) (node 0 empty (tip
  (-17407378527300)) empty empty empty) empty (tip (-24231416133819))) (node 0 empty (tip
  (-11839973385453)) (node 0 empty (tip (-17407324198696)) empty empty empty) empty empty))
  (node 0 empty (node 0 empty empty (tip (-23243350315977)) empty (tip (-45377710836921))) (node
  0 empty (tip 155778839812) empty (node 0 empty (tip (-31473372056559)) empty empty empty) (tip
  (-24231384400647))) empty (node 0 empty (tip (-4261048170796)) empty (node 0 empty (tip
  (-31473340522823)) empty empty empty) empty)) (node 0 empty (node 0 empty empty (tip
  (-19666401645726)) empty empty) (node 0 empty (tip (-8338231147145)) empty empty (node 0 empty
  (tip (-12915060599212)) empty empty empty)) (node 0 empty empty empty empty (node 0 empty (tip
  (-12915102888838)) empty empty empty)) empty)) empty empty empty empty) empty) empty empty)
  empty empty empty)

theorem g02_eq : rect cols0 cols2 = g02 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g03 : Table :=
  (node 0 empty (node (-1042167062394850) (node 0 empty (node (-180414052338166) (node 0 empty
  empty (node (-229281033119134) empty empty empty (tip (-21527447802013)) empty) empty empty)
  empty (node (-621017161597514) (node 0 empty empty empty (tip (-21527467208530)) empty) (tip
  (-21672081249200)) empty (tip (-356128012600948)) empty) empty empty) (node (-816669372487908)
  (node 0 empty (node 235037034868339 (node 0 empty empty empty (tip 3732548687822) empty) empty
  (node 0 empty empty empty (tip (-30073900935174)) empty) (node (-138881875588207) empty empty
  empty empty (tip (-20203581179012))) empty) (node 0 (node 0 empty (tip (-47243342973498))
  empty (node (-2029925579251) empty (tip (-6071324643914)) empty empty (tip (-474334486694)))
  empty) (node 69379493527478 empty empty (tip (-17416317576801)) (tip (-50778283171686)) empty)
  empty (node (-335193807810964) (node 0 empty (tip (-6071341756524)) empty empty (tip
  (-474337262111))) (tip (-35881199440886)) (tip (-3504885401803)) empty (tip
  (-73167832478126))) empty) (node (-575531383584252) (node 0 empty (tip (-49862849981717))
  empty empty (node 0 empty (tip (-3846908539813)) (tip (-1605938235438)) empty empty)) (node
  20433213656838 empty empty (tip (-3681318971121)) (tip (-16492153351903)) empty) (node
  (-14126926558409) empty (tip (-31558502705882)) empty empty (tip (-12571780100656))) empty
  (node (-140382121498249) (node 0 empty (tip (-3846929751195)) (tip (-1605938033968)) empty
  empty) (tip (-22568385553553)) (tip (-16438632600417)) empty empty)) empty) (node
  404929207611562 (node 0 empty empty empty (tip (-19070118109173)) empty) empty empty (tip
  (-545634528325592)) empty) empty (node (-1471633999275134) (node 0 empty (node 47807048616661
  empty empty (node 0 empty empty empty empty (tip (-4830410426445))) (node 0 empty empty empty
  empty (tip (-8303671168131))) (tip (-37685598837696))) empty (node 0 empty (node
  64148958166948 empty empty empty empty (tip (-11771793541470))) (node 0 empty (tip
  9125617634126) empty empty (tip (-15173658892072))) empty (node (-75085769703839) empty (tip
  10766815799750) empty empty empty)) (node (-94142593873489) empty (tip 42246921447789) (node 0
  empty (tip 8324948145458) empty empty empty) (node 0 empty (tip 9790565365269) empty empty
  empty) empty)) (tip 430933075500821) (tip (-208503292339210)) empty (tip (-423880448434657)))
  empty) empty empty) empty (node (-1484182334376269) (node 0 empty (node 0 empty empty (node 0
  empty empty empty (tip (-87186670140384)) empty) (node (-312230169210484) empty empty empty
  empty (tip (-57437499825551))) empty) (node 0 (node 0 empty empty empty (node 0 empty (tip
  64148999065934) empty empty (tip (-75085759480831))) empty) (node 352937572783123 empty empty
  (tip 39749948792446) (tip (-433773339683154)) empty) empty (node (-730329163767490) empty (tip
  459981253352135) (tip (-73308562274517)) empty (tip (-446155518031770))) empty) (node 0 (node
  0 empty (node 0 empty empty (node 0 empty empty empty empty (tip (-4830413154849))) (node 0
  empty empty empty empty (tip (-8303673257703))) (tip (-37685592320347))) empty (node 0 empty
  (node 0 empty empty empty empty (tip (-11771795355403))) (node 0 empty (tip 9125633876066)
  empty empty (tip (-15173669292997))) empty (node 0 empty (tip 10766834587319) empty empty
  empty)) (node 0 empty (tip 42246943841295) (node 0 empty (tip 8324956919475) empty empty
  empty) (node 0 empty (tip 9790579308138) empty empty empty) empty)) (node 171830187004303
  empty empty (tip (-131067956467005)) (tip 41611189704344) (tip (-15329826113706))) (node 0
  empty (tip 127809006130827) empty empty (tip (-56498636970124))) empty (node
  (-100198647167983) empty (tip 105833194102800) (tip (-134500853597119)) empty empty)) empty)
  (node (-152230027576584) (node 0 empty (node 0 empty empty (node 0 empty empty empty (tip
  (-8881003593610)) empty) (node 0 empty empty (tip 12505322066440) empty (tip
  (-14141579706030))) empty) empty (node 0 empty (node 0 empty empty (tip 7256930176548) empty
  empty) empty empty (node 0 empty empty (tip 9432593341369) empty empty)) empty) empty empty
  empty empty) empty (node (-752816904826509) (node 0 empty (node 0 empty empty (node 0 empty
  empty empty empty (tip (-29702619872185))) (node 0 empty empty (tip (-38632124203905)) empty
  (tip (-43307324209368))) (node 0 empty empty (tip (-26240342588162)) empty empty)) (node 0
  empty (node 0 empty empty empty empty (tip (-4597316992774))) empty (node 0 empty (tip
  19700060961033) empty empty (tip (-9923776182582))) (node 0 empty (tip 31588801210055) empty
  empty empty)) (node 0 empty (node 0 empty empty (tip (-51542053184887)) empty (tip
  (-120766204566010))) (node 0 empty (tip 69461198238146) empty empty (tip (-59210770907462)))
  empty (node 0 empty (tip 57848166648371) empty empty empty)) (node 0 empty empty (node 0 empty
  (tip 13314935839016) empty empty empty) empty empty)) empty empty empty empty) empty) empty
  empty) empty empty empty)

theorem g03_eq : rect cols0 cols3 = g03 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g04 : Table :=
  (node 0 empty (node (-1292073183851247) (node 0 empty (node (-73173487785359) (node 0 empty
  (tip 27376929715774) (node (-72159720357981) (node 0 empty empty empty (tip 36143029879578)
  empty) (node 0 empty empty empty (tip 12422630125795) empty) empty (node 18617976475192 empty
  empty empty empty (tip 25195381090667)) empty) empty empty) empty (node (-45251252920834)
  (node 0 empty empty empty (tip (-48507666827589)) empty) (tip 18645151355097) empty (node
  (-188425453270443) empty empty empty empty (tip (-42925510558974))) empty) empty empty) (node
  (-1159928640150279) (node 0 empty (node 217789319410558 (node 0 empty empty empty (tip
  10338164221416) empty) empty (node 0 empty empty empty (tip (-13450182332305)) empty) (node
  (-277117916761883) empty empty empty empty (tip (-21018215137305))) empty) (node 0 empty (node
  0 empty empty empty (tip (-25540152697476)) empty) empty (node 0 empty empty empty empty (tip
  (-6313281049040))) empty) (node (-908161226826576) (node 0 empty (node (-137025866756461)
  empty empty empty empty (tip (-3654899631772))) (node 0 empty (tip (-22566663481556)) empty
  empty (tip 2814031828092)) empty (node (-1535245211802) empty (tip (-17878117938820)) (tip
  2877483518664) empty empty)) (node 294800976054658 (node 0 empty empty empty empty (tip
  (-3654892852672))) empty (node (-2067095938254) empty empty empty empty (tip
  (-4798515257387))) (tip 553263196698) (tip (-86167332202255))) (node (-33404196120900) (node 0
  empty (tip (-22566632567738)) empty empty (tip 2814032327019)) (tip (-43723826310568)) empty
  (tip 12700445578324) (node (-54589552967305) empty (tip (-28441765499515)) empty empty empty))
  empty (node (-318905291709321) (node 0 empty (tip (-17878091945648)) (tip 2877481790428) empty
  empty) (tip (-43219241104609)) (node (-9391444610107) empty (tip (-23357143260335)) empty
  empty empty) (tip 9917316681249) empty)) empty) (node 440068632016267 (node 0 empty empty
  empty (tip (-184186380710520)) empty) empty (tip 104699057881299) (node (-516192992228710)
  empty empty empty empty (tip (-126872204424673))) empty) empty (node (-957308262497725) (node
  0 empty (node 91614425655242 empty empty (node 0 empty empty empty empty (tip
  (-11865669133122))) (node 0 empty empty empty empty (tip (-7721955557588))) (tip
  (-47749009229408))) (node 0 empty (node 84684535153493 empty empty empty empty (tip
  (-11865687915319))) empty (node 0 empty (tip 13627225273918) empty empty (tip
  (-9214234921135))) (node (-45513661085526) empty (tip 10664885681365) empty empty empty))
  empty (node (-39713779375624) empty (node 30673434673890 empty empty (tip (-4804576694028))
  empty empty) (node (-56724628830474) empty (tip 6202616058222) empty empty empty) (node 0
  empty (tip 4606164390055) (tip (-11531126942739)) empty empty) empty)) (node 134419307147458
  empty empty empty empty (tip (-41636574319783))) (tip 7801524735455) empty (tip
  (-422431273210451))) empty) empty empty) empty (node (-463810357364170) (node 0 empty (node 0
  empty empty (node 0 empty empty empty (tip (-63631899478741)) empty) (node (-355617151207152)
  empty empty empty empty (tip (-113017042013839))) empty) (node 0 empty (node 0 empty empty
  empty (tip (-37401765222008)) empty) empty (node 0 empty empty empty empty (tip
  (-30674979430040))) empty) (node 0 (node 0 empty (node 0 empty empty (node 0 empty empty empty
  empty (tip (-11865668297961))) (node 0 empty empty empty empty (tip (-7721952497703))) (tip
  (-104473711305977))) (node 0 empty (node 84684517680353 empty empty empty empty (tip
  (-11865687080164))) empty (node 0 empty (tip 13627216223108) empty empty (tip
  (-9214235816575))) (node (-45513670200866) empty (tip 10664870019727) empty empty empty))
  empty (node 0 empty (node 30673420837142 empty empty (tip (-4804583122490)) empty empty) (node
  0 empty (tip 6202607846400) empty empty empty) (node 0 empty (tip 4606157604383) (tip
  (-11531140096835)) empty empty) empty)) (node 218532871569491 empty empty (node 15808599768326
  empty empty empty empty (tip (-40974800081005))) (tip 35693154927376) (tip
  (-273188755697240))) (node 0 empty (tip 172011509079852) empty (tip (-54788285720743)) (node
  (-232994189437431) empty (tip (-4063357123182)) empty empty empty)) empty (node
  (-377440842355199) empty (tip 47598937821834) (node (-153985321701379) empty (tip
  (-13738125251050)) empty empty empty) (tip (-37495211146324)) empty)) empty) (node
  (-7301581903658) (node 0 empty empty (node 0 empty (node 0 empty empty empty (tip
  (-6424662848304)) empty) empty (node 0 empty empty empty empty (tip (-6791318845914))) empty)
  (node 0 empty (node 0 empty empty (tip 2194527811789) empty (tip (-6047114818792))) (node 0
  empty empty empty empty (tip (-6791329303771))) empty (node 0 empty empty (tip
  (-1619380078693)) empty empty)) empty) empty empty empty empty) empty (node (-865124462467456)
  (node 0 empty (node 0 empty empty (node 0 empty empty empty empty (tip (-48025009560569)))
  (node 0 empty empty (tip 11480067063686) empty (tip (-33723818671612))) (node 0 empty empty
  (tip 1656833975176) empty empty)) (node 0 empty (node 0 empty empty empty (node 0 empty empty
  empty empty (tip (-3356734701061))) (tip (-82132919315453))) empty (node 0 empty (tip
  25678333013696) empty empty (node (-34264884815789) empty (tip (-1076517071909)) empty empty
  empty)) (node 0 empty (tip 5869455367940) empty (node 0 empty (tip (-6458865041340)) empty
  empty empty) empty)) (node 0 empty (node 0 empty empty (tip (-10110201478272)) empty (tip
  (-17056756017856))) (node 0 empty empty empty empty (tip (-6089961988310))) empty empty) (node
  0 empty (node 0 empty empty (tip (-19028299917912)) (node 0 empty empty (tip (-4408075579271))
  empty empty) empty) (node 0 empty (tip (-3963311691682)) empty (node 0 empty (tip
  (-8815569834845)) empty empty empty) empty) (node 0 empty empty (node 0 empty (tip
  (-8815581118326)) empty empty empty) empty empty) empty)) empty empty empty (tip
  (-201527876367054))) empty) empty empty) empty empty empty)

theorem g04_eq : rect cols0 cols4 = g04 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g05 : Table :=
  (node 0 empty (node (-1693822552146867) (node 0 empty (node 0 empty empty (node
  (-184662490226818) empty (tip (-36895877888882)) empty (node (-132705190825594) empty empty
  empty empty (tip (-64287731763005))) empty) empty empty) (node (-2328747244822469) (node 0
  empty (node (-272345566420324) (node 0 empty empty (node 5996658857555 empty (tip
  (-3585545053800)) empty (tip (-4996287507560)) empty) (node 9498182028634 empty (tip
  (-3585548756090)) empty empty (tip (-9104241043314))) empty) empty (node (-42680937281395)
  empty empty empty (tip (-14947920763498)) empty) (node (-96140800302185) empty empty (tip
  2993228045575) empty (tip (-8455467489237))) empty) empty (node (-64543178621349) (node 0
  empty (node (-652209983280) empty empty empty (tip 9492615) (tip (-331724493957))) (node 0
  empty empty empty (tip 8998139) (tip (-1579939323739))) empty (tip (-1607606530293))) (node
  (-200422358655459) empty empty (node (-13557661451999) empty empty empty empty (tip
  (-2866685099792))) (tip (-26823499961310)) (node (-22034814511017) empty empty (tip
  (-4614203906670)) empty empty)) (node (-77787910071882) empty (node (-68471557285192) empty
  empty empty empty (tip (-7665198097193))) empty empty (node (-27185852653434) empty (tip
  (-24450085904803)) empty empty empty)) empty (node (-100958243848788) empty (node
  (-71521776218873) empty empty (tip (-4614191675734)) empty empty) (node (-4915191958633) empty
  (tip (-29534697263913)) empty empty empty) (tip (-3201357633505)) empty)) empty) (node
  395864586469304 empty empty empty (node (-179453904634370) empty empty empty empty (tip
  (-62926851805619))) empty) empty (node (-1712823668530854) empty (node 368056577779197 empty
  empty empty empty (tip (-148162646027666))) (tip (-157341715650860)) empty (node
  (-652250210932206) empty (tip 195645301149254) empty empty empty)) empty) empty empty) empty
  (node (-790653433391167) (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node
  11344685061378 empty empty empty (tip 5680625368158) empty) empty (node 21285568420076 empty
  (tip 5382791428519) empty empty (tip 887855005486)) empty) (node 0 empty (node 11344695388972
  empty empty (tip 5680621409364) empty empty) (node 17116096278593 empty (tip 2289466488923)
  empty empty empty) empty (node 13404317032784 empty (tip 3093325168738) (tip 887848821216)
  empty empty)) empty) empty empty empty empty) empty (node 0 (node 0 empty (node 0 empty empty
  empty empty (tip (-41372513086937))) (node 0 empty (node 0 empty empty empty (tip
  (-1991818357734)) (tip (-216176261413))) empty (node 0 empty empty empty empty (tip
  (-3248024619515))) (node (-22823171135161) empty empty empty (tip (-2103805643318)) empty))
  empty (node 0 empty (node 0 empty empty (tip (-6765294869667)) (tip (-539982066468)) empty)
  (node 0 empty empty empty (tip (-2103792849638)) empty) (node 0 empty empty (tip
  (-7685429636322)) empty empty) empty)) (node 302254045294980 empty empty (node
  (-190945027043242) empty empty empty empty (tip (-60084424095962))) (tip 33870768667606) (node
  (-235593593551932) empty empty (tip (-53641893818971)) empty empty)) (node 0 empty (node
  107283893815901 empty empty empty empty (tip (-101059290651569))) empty empty (node
  (-225300874403154) empty (tip 33260648504738) empty empty empty)) empty (node
  (-320454681381988) empty (node 243204787909016 empty empty (tip (-53641926557376)) empty
  empty) (node (-15106269189828) empty (tip 42935397707201) empty empty empty) (tip
  (-37217021142755)) empty)) empty) (node (-123654801239002) (node 0 empty empty empty (node 0
  empty (node 0 empty empty (tip 11004100222793) empty (tip (-10998536852057))) (node 0 empty
  empty empty empty (tip (-6444680078985))) empty (node 0 empty empty (tip 10390474159761) empty
  empty)) empty) empty empty empty empty) empty (node (-737177823218249) (node 0 empty (node 0
  empty empty (node 0 empty empty empty empty (tip (-3718782028541))) (node 0 empty empty (tip
  (-40267193643060)) empty (tip 3472386893302)) (node 0 empty empty (tip (-60956209096707))
  empty empty)) (node 0 empty (node 0 empty empty empty (node 0 empty empty empty empty (tip
  (-13993783283783))) (node (-63820403854730) empty empty empty (tip (-12258770164769)) empty))
  empty (node 0 empty (node 4085063860733 empty empty empty empty (tip (-17350533293365))) empty
  empty (node (-27964451973832) empty (tip 3293417741460) empty empty empty)) (node 0 empty
  (node 42060020586553 empty empty empty (tip (-12258781120906)) empty) empty (node 0 empty (tip
  8675755462359) empty empty empty) empty)) empty (node 0 empty (node 0 empty empty (node
  (-60956290773452) empty empty empty (tip (-19196980467609)) empty) (node 0 empty empty (tip
  (-19196996952657)) empty empty) empty) (node 0 empty (node 22894401907845 empty empty empty
  (tip (-19196987233272)) empty) empty (node 0 empty (tip (-17606609)) empty empty empty) empty)
  (node 0 empty (node 0 empty empty (tip (-23605089539561)) empty empty) (node 0 empty (tip
  (-11791849)) empty empty empty) empty empty) empty)) empty empty empty (tip
  (-277343368206251))) empty) empty empty) empty empty empty)

theorem g05_eq : rect cols0 cols5 = g05 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g06 : Table :=
  (node 0 empty (node 0 (node 0 empty (node (-76923413198577) (node 0 empty empty (node
  (-222575203723567) (node 0 empty (tip (-22289917994329)) empty (tip (-3377656146963)) empty)
  (node 32108236615387 empty empty empty (tip 1964865135786) empty) empty (node (-735049677015)
  empty (tip 29501060906731) empty empty (tip (-13143697706530))) empty) empty empty) empty (tip
  (-91346436740942)) empty empty) (node 0 (node 0 empty (node 0 (node 0 empty (node 0 empty
  empty (tip (-8716246287885)) (tip (-2315480433318)) empty) empty (node 0 empty (tip
  (-3585579003759)) empty empty empty) empty) empty (node (-38907304154477) (node 0 empty (tip
  (-4090145862695)) empty (tip (-4996290144522)) empty) (node 12734528943830 empty empty empty
  (tip 6885798001243) empty) empty (node (-12569721465341) empty (tip (-8180323779037)) empty
  empty (tip 3779989606809)) empty) (node (-18795700907455) (node 0 empty (tip 504614108295)
  empty empty (tip (-9104236639155))) (node 25872674174816 empty empty empty empty (tip
  (-181426169029))) (node (-3535386376665) empty (tip 504601312028) empty empty (tip
  (-2458970168774))) empty (node (-16068296837829) empty (tip 504601563606) empty empty empty))
  empty) (node 0 empty (tip (-150622932744458)) empty (tip (-37467879689663)) empty) (node 0
  (node 0 empty empty empty (node 0 empty (tip (-1794141570749)) empty empty (tip 14925828))
  (node 0 empty empty empty (tip 5349786) empty)) (node (-3210466603910) (node 0 empty empty
  empty (tip 10797587) (tip (-331722803534))) empty (node (-1223864900756) empty empty empty
  (tip 8761592) (tip 156860221279)) (node 4927841915118 empty empty empty empty (tip 5755943))
  (node (-3186591479117) empty empty empty (tip 7197915) empty)) (node (-17737644476348) (node 0
  empty empty empty empty (tip (-1579942285227))) empty empty empty empty) empty empty) empty)
  (node 368656313626023 (node 0 empty empty (node 7123856956108 empty (tip 12987677310845) empty
  (node 0 empty (tip 3189049222645) empty empty empty) empty) (node (-94525734551870) empty
  (node (-1642953050948) empty empty (tip 5680622965802) empty empty) (node 17116107581847 empty
  (tip 1144726825216) empty empty empty) empty (node 0 empty (tip 1049044839955) (tip
  887850286375) empty empty)) empty) empty (node 106094845675525 empty empty empty (tip
  (-27327900944095)) empty) (node (-40724407069838) empty empty (tip 14247665779672) empty (tip
  (-50019360947564))) empty) empty (node (-247312829475496) (node 0 empty (tip 15214427911787)
  (node 0 empty (node 0 empty empty empty (tip (-1991816864951)) (tip (-216179511762))) empty
  (node 4169463039131 empty empty empty empty (tip (-3248032319066))) (node (-22823213310895)
  empty empty empty (tip (-2103802832331)) empty)) empty (node (-12718597149750) empty (node 0
  empty empty (tip (-6765298719037)) (tip (-539978672196)) empty) (node (-41372464765392) empty
  empty empty (tip (-2103790038762)) empty) (node 13404300975543 empty empty (tip
  (-7685424807328)) empty empty) empty)) (node (-24567439813563) empty empty (tip
  (-39934699926958)) empty (tip 10669998114129)) (node (-52012508672813) empty (tip
  3450671091663) empty empty (tip 7463734033250)) empty (node (-14641922249398) empty (tip
  2768273169264) (tip (-39934702773485)) empty empty)) empty) empty empty) empty (node
  (-327709264580190) (node 0 empty (node 0 (node 0 empty (node 0 empty empty (tip
  43050221024626) (tip 98460735485979) empty) empty (node 0 empty (node 11344678829999 empty
  empty empty empty (tip 5680625372326)) (node 0 empty (tip 3093324287153) empty empty (tip
  887845035706)) empty (node 17116092983096 empty (tip 2289457763777) empty empty empty)) empty)
  empty (node (-256717808854641) empty (node 65082209405046 empty empty empty (tip
  23654332223845) empty) empty (node (-41770324196062) empty (tip 25975320750675) empty empty
  (tip 36866948161412)) empty) (node (-255266346929668) empty (node 25950654668044 empty empty
  empty empty (tip 27658727176804)) (node (-147380447591105) empty (tip (-1642998413332)) empty
  empty (tip 36765598873200)) empty (node 1492219640811 empty (tip (-1642963480890)) empty empty
  empty)) empty) (node 0 (node 0 empty (node 0 empty empty empty (node 0 empty empty (tip
  24227388132089) empty empty) empty) empty (node 0 empty (node (-65527402886355) empty empty
  (tip 21046426316788) empty (tip (-7508312214719))) (node 0 empty (tip (-11294929842722)) empty
  empty (tip (-7436680))) empty (node (-21930362468778) empty (tip (-13004412933101)) (tip
  18997766937334) empty empty)) empty) empty empty empty empty) (node 0 empty (node
  145337096396672 empty empty (node (-56226386880833) empty empty empty (tip 17116122877872)
  (tip (-30432823680983))) (node 83841544217922 empty empty empty empty (tip (-21930365545157)))
  (node (-42417139488455) empty empty empty (tip 17116093515435) empty)) (node 0 empty (tip
  12899955173261) empty empty empty) empty (node 0 empty (tip 26794984981182) (tip
  (-50795114862682)) empty empty)) empty) (node 335808753039448 (node 0 empty empty (node 0
  empty empty empty (node 0 empty (tip 33860609786594) empty empty empty) empty) (node 0 empty
  (node 0 empty empty (tip 18904980456735) empty empty) (node 0 empty (tip 20606389946565) empty
  empty empty) empty (node 0 empty (tip 15547331795454) (tip 3082926507189) empty empty)) empty)
  empty empty (tip (-3950185013691)) empty) empty (node (-218868925094760) (node 0 empty (node 0
  empty empty (node 0 empty (node 0 empty empty empty empty (tip 4857154887858)) empty (node
  (-6701919712538) empty (tip 1144708869885) empty empty (tip 6179414914043)) (node
  (-12038181790944) empty (tip 1144722089980) empty empty empty)) (node 0 empty (node 0 empty
  empty (tip 4208367831039) empty (tip 4857126525012)) (node (-11126526854186) empty (tip
  3189033067092) empty empty (tip 6179381383884)) empty (node (-15590773863353) empty (tip
  3189033749389) (tip 5010171641999) empty empty)) (node 0 empty (node 0 empty empty (tip
  3737505359013) empty empty) (node (-5532408462365) empty (tip 1049041016554) empty empty
  empty) (node (-5198527451521) empty (tip 1049032300106) (tip 5097375865791) empty empty)
  empty)) (node 0 empty (node 0 empty empty (node 0 empty empty empty empty (tip 2792128)) (node
  0 empty empty (tip 5680628767267) empty (tip 438266816563)) (node (-1704263682456) empty empty
  (tip 5680623458940) empty empty)) empty empty empty) empty (node 0 empty (node 0 empty empty
  (node (-6274415028476) empty empty empty empty (tip 887843020070)) (node 0 empty empty (tip
  (-6414938754312)) empty (tip 887860639519)) (node 0 empty empty (tip (-7508308701931)) empty
  empty)) empty empty empty)) (tip 75629013901479) empty empty (tip 7942264340991)) empty) empty
  empty) empty empty empty)

theorem g06_eq : rect cols0 cols6 = g06 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g07 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 (node 0 empty (node 0 empty empty (node 0
  (node 0 empty (tip 504593303287) empty empty empty) (node 2772524206627 empty empty empty (tip
  (-9201332802771)) empty) empty (node (-4636336768068) empty (tip 1009199700204) empty empty
  (tip (-2458951930507))) empty) (node (-56128882340652) (node 0 empty (tip (-7675726547014))
  empty empty empty) (node (-2996805505843) empty empty (tip (-17432419240579)) empty (tip
  (-2134073404969))) (node 2062524678306 empty (tip (-7675706814239)) empty empty (tip
  3780012865618)) empty (node (-9654898917942) empty (tip (-7675725142093)) empty empty empty))
  empty) empty (node 0 empty empty (node 0 (node 0 empty empty empty (tip 7369087) empty) (node
  1015536876948 empty empty empty (tip 8882867) (tip 156867781412)) empty (node 407489786990
  empty (tip (-1794131254519)) empty empty (tip 9921988)) (node (-2956709408740) empty empty
  empty (tip 3972141) empty)) empty (node (-7276090468833) (node 0 empty empty empty (tip
  6978838) empty) (node (-1098007239152) empty empty empty (tip 6526683) empty) (node 0 empty
  empty empty (tip 10556431) empty) (node 573586314448 empty (tip (-1794145341194)) empty empty
  empty) empty)) empty) (node 48083310939997 (node 0 empty empty (node (-39934706626787) empty
  (node (-1643004678328) empty empty empty (tip 5680623596854) empty) empty (node 17116099889471
  empty (tip 2193733093825) empty empty (tip 887860750973)) empty) (node (-25687087398542) empty
  (node 24332363279675 empty empty empty empty (tip 5680627143630)) (node 0 empty (tip
  4238073393835) empty empty (tip 887839290219)) empty (node 17116097803722 empty (tip
  4333756434889) empty empty empty)) empty) empty (node (-105972781013008) empty empty empty
  (tip (-10140025474918)) empty) (node (-15026903013890) empty empty (tip (-79869396978772))
  empty (tip 10670092927562)) empty) empty (node (-121442105081699) empty (node 157300798986696
  empty empty (tip (-25687049977133)) empty (tip (-50019278158624))) (node (-70879446173506)
  empty (tip (-304696775111672)) empty empty (tip (-44931756762065))) empty (node
  (-47148836782430) empty (tip 2768347362129) (tip (-25687079397127)) empty empty)) empty) empty
  empty) empty (node (-371290425219833) (node 0 empty (node 0 empty empty (node 0 empty (node
  6847120889200 empty empty empty (tip 74806402886778) empty) empty (node (-53818427834144)
  empty (tip (-3285912582100)) empty empty (tip 36765646320056)) empty) (node (-103575076735949)
  empty (node 109531930065340 empty empty (tip 86100599094685) empty (tip 70801977104059)) (node
  (-81201964486243) empty (tip 24332336793009) empty empty (tip 36866994235059)) empty (node
  (-64425319778924) empty (tip 24332336966261) empty empty empty)) empty) empty (node 0 empty
  (node 0 empty empty (tip (-34109784391946)) empty (tip (-5612312155597))) (node 0 empty (node
  56885816846284 empty empty empty (tip 17116095716773) (tip (-30432811504842))) empty (node
  45657968985224 empty (tip (-65527460160927)) empty empty (tip (-21930358752618))) (node
  (-39512563622734) empty empty empty (tip 17116072199299) empty)) empty (node (-58047417567689)
  empty (node 22245892204590 empty empty empty (tip 17116094593955) empty) (node
  (-56760333332854) empty empty empty (tip 17116109945407) empty) (node 45298114931878 empty
  (tip (-65527405634986)) empty empty empty) empty)) empty) (node 259438910180015 (node 0 empty
  empty (node 0 empty (node 0 empty empty empty (tip 16404566666622) empty) empty (node 0 empty
  (tip 13226628791994) empty empty (tip 1296508735448)) empty) (node 0 empty (node 0 empty empty
  empty empty (tip 14699759793413)) (node 0 empty (tip 24923046057333) empty empty (tip
  (-4768808703117))) empty (node 0 empty (tip 28143561731864) empty empty empty)) empty) empty
  empty (tip (-178742955528736)) empty) empty (node (-164221608643149) (node 0 empty (node 0
  empty empty (node 0 empty (node 0 empty empty empty (tip 24227466271677) (tip 14140596161913))
  empty (node (-12801139874675) empty (tip 4238074656540) empty empty (tip 6179392161216)) (node
  (-23495166542600) empty (tip 4238064143110) empty empty empty)) (node 0 empty (node 0 empty
  empty (tip 16838048874700) empty (tip 14140602094319)) (node (-15775874246959) empty (tip
  2193765591400) empty empty (tip 6179425691412)) empty (node (-19440010313132) empty (tip
  2193764708187) (tip 5097385959866) empty empty)) (node 0 empty (node 0 empty empty (tip
  17308953050979) (tip 24227453332204) empty) (node (-19223484726777) empty (tip 4333749033862)
  empty empty empty) (node (-16170071988747) empty (tip 4333747068329) (tip 5010169832344) empty
  empty) empty)) (node 0 empty (node 0 empty empty empty empty (tip (-2068194980692))) empty
  (node 0 empty (node 4610011735421 empty empty (tip 5680624344860) empty (tip 438273239440))
  (node 0 empty (tip (-11294932524808)) empty empty (tip (-3904665))) empty (node
  (-1207622151884) empty empty (tip 5680621749175) empty empty)) (node 0 empty (node
  6408423893675 empty empty (tip 5680620544749) empty empty) (node 0 empty (tip
  (-11294951950015)) empty empty empty) (node 0 empty empty (tip 5680626477584) empty empty)
  empty)) empty (node 0 empty empty (node 0 empty (node 5980144429997 empty empty empty empty
  (tip 887855386848)) empty (node 0 empty empty empty empty (tip 887855825391)) (node 0 empty
  (tip (-13004496410018)) empty empty empty)) (node 0 empty (node 0 empty empty (tip
  (-6414922132208)) empty (tip 887843517348)) (node 0 empty empty empty empty (tip
  887832339003)) empty (node 0 empty (tip (-13004389647178)) (tip (-7508313092879)) empty
  empty)) empty)) (tip 151257887441542) empty empty (tip 7942576554808)) empty) empty empty)
  empty empty empty)

theorem g07_eq : rect cols0 cols7 = g07 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g11 : Table :=
  (node 3349876714178849 empty (node (-104349975877074) (node 0 empty (node 223735463348492
  (node 0 empty empty (node 51014418331338 (node 0 empty (tip 4330695022692) empty (tip
  58683784146452) empty) (node 132619985903366 empty empty empty (tip 14089195138868) empty)
  empty (node 42382418427202 empty (tip (-2598064893506)) empty empty (tip 21801497435708))
  empty) empty empty) empty empty empty empty) (node (-1865938427213558) (node 0 empty (node
  8020484420718 (node 0 empty (node 0 empty empty (tip 3185410044186) empty empty) empty (tip
  4816126478190) empty) empty empty empty empty) (node 0 empty (tip (-216228811720974)) empty
  empty empty) (node (-119609807902686) (node 0 empty empty empty (node 0 empty (tip
  (-1942724251814)) empty empty empty) (tip 32129722792046)) (node (-12914879323406) empty empty
  (tip 30596330288688) empty (tip 4626616737364)) (node 194452497012080 empty empty empty empty
  (tip (-3849358966220))) empty (tip (-295241944580))) empty) (node 1885763368447440 (node 0
  empty empty empty (tip 8864850974860) empty) empty (tip 24678827724562) (node
  (-87416814751434) empty empty empty empty (tip 8083765322638)) empty) empty (node
  (-1524824177367084) empty (node 207885482457160 empty empty (tip 301028198726) empty empty)
  (tip 9513493623426) empty (node (-223981396337572) empty (tip 3223484527636) (tip
  3144378045866) empty empty)) empty) empty empty) empty (node (-510389083420562) (node 0 empty
  (node 0 (node 0 empty (node 0 empty empty (tip 92168243191670) (tip 103170363229032) empty)
  empty empty empty) empty empty empty empty) (node 0 (node 0 empty (node 0 empty empty empty
  (node (-49236549093448) empty empty (tip 7062035914130) empty empty) empty) empty (node 0
  empty (tip (-122364242087216)) (node 0 empty (tip (-28132106629302)) empty empty empty) empty
  (node 0 empty (tip (-25830228825380)) (tip 25298341524010) empty empty)) empty) empty empty
  empty empty) empty empty) (node 1571551333829060 empty empty (tip 93926301040700) (node
  (-28979509581956) empty empty (tip 49932743165722) empty (tip (-4383948827298))) empty) empty
  (node (-319981751267912) empty (node 848980250610610 empty empty (node (-1568041000932) empty
  empty empty empty (tip (-380465178772))) empty (node 2647662626984 empty empty (tip
  (-3970168862058)) empty empty)) empty empty (node (-133085899619212) empty (tip
  107308857613248) (node 0 empty (tip 11072523059718) empty empty empty) empty empty)) empty)
  empty empty) empty empty empty)

theorem g11_eq : rect cols1 cols1 = g11 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g12 : Table :=
  (node 0 empty (node (-358370659869162) (node 0 empty (node (-8933511803417) (node 0 empty
  empty (tip (-2979833775308)) empty empty) empty (node (-14988203220348) empty empty empty (tip
  12780760831745) empty) empty empty) (node (-36243904865265) (node 0 empty (node
  (-71062780986688) (node 0 empty empty (node (-4357987232865) empty empty empty (tip
  76110364297) empty) (node 5575867204146 empty empty (tip (-978555980432)) empty empty) empty)
  empty (node (-18870209029821) (node 0 empty empty empty (tip 76110695437) empty) empty empty
  (tip (-8336442391822)) empty) (node (-78114576252952) (node 0 empty empty (tip
  (-978557697173)) empty empty) (node 0 empty empty (tip 3185403019978) empty empty) (tip
  (-5742156250076)) empty (tip (-4765758714206))) empty) empty (node (-40107115610240) (node 0
  empty (node (-39828735813691) empty empty (tip 3162493466727) empty empty) empty empty (node 0
  empty (tip (-21993696563884)) empty empty empty)) (node (-205114168955450) (node 0 empty empty
  (tip 3162504084811) empty empty) empty (tip (-35502792656712)) empty (tip (-10795338196576)))
  (node (-51468059042468) empty (tip (-37842369147674)) empty (node 0 empty (tip
  (-971311020003)) empty empty empty) empty) empty (node (-49179295635028) (node 0 empty (tip
  (-21993705968827)) empty empty empty) (tip (-39834171768183)) (tip (-26293725221587)) (node 0
  empty (tip (-971400124227)) empty empty empty) empty)) empty) (node 17674668918610 (node 0
  empty empty empty (tip (-30796173428415)) empty) empty empty (tip (-148399750966383)) empty)
  empty (node (-436003130562930) (node 0 empty (node (-101503927755804) empty empty (node
  (-26163228859540) empty empty empty (tip 1991815603056) empty) (node 26006722253038 empty
  empty (tip 2099727) empty empty) (node (-17417089868166) empty empty (tip (-688914862151))
  (tip 539983546581) empty)) (node 0 empty (tip 7285375936907) empty (tip 19025937324918) (node
  (-9277611459853) empty empty empty (tip 925299594761) empty)) empty (node 0 empty (tip
  (-56945840241178)) (node 0 empty (tip (-16772943898910)) empty (tip 4707247789863) empty)
  (node 10805361132588 empty (tip (-11977375362329)) empty empty empty) empty)) (tip
  (-12397063711752)) (node 0 empty (tip (-216228772390179)) empty empty empty) empty (tip
  (-108593963880954))) empty) empty empty) empty (node (-169925572509490) (node 0 empty (node 0
  (node 0 empty empty (node 0 empty empty empty (tip 19025905949380) empty) (node 0 empty empty
  (tip 26006715905882) empty (tip 10805386332441)) empty) empty (node (-240794695123293) empty
  (node 0 empty empty empty (tip 51585200585556) empty) empty (tip (-91922479359303)) empty)
  (node (-327002283273620) empty (node 0 empty empty (tip 92168163177238) empty (tip
  51585059070473)) (tip (-122839037817789)) empty (tip (-80118602050672))) empty) empty (node 0
  (node 0 empty (node 0 empty empty (node (-26163254514613) empty empty empty (tip
  1991820997511) empty) (node 0 empty empty (tip (-7395324)) empty empty) (node
  (-17417084992907) empty empty (tip (-688922236755)) (tip 539989702701) empty)) (node 0 empty
  (tip 7285370365087) empty empty (node (-9277593813367) empty empty empty (tip 925289738151)
  empty)) empty (node 0 empty (tip (-56945831082860)) (node 0 empty (tip (-16772940645874))
  empty (tip 4707254741070) empty) (node 0 empty (tip (-11977375983694)) empty empty empty)
  empty)) (node (-16542195211243) empty empty (tip (-78917285461375)) (node 0 empty empty (tip
  (-24618274356774)) empty empty) (tip (-73656867600273))) (node 0 empty (tip 73434964997661)
  empty (node 0 empty (tip (-61182001389425)) empty empty empty) (tip (-41373897740730))) empty
  (node (-128546506491323) empty (tip 19067286848065) (tip (-126342843933013)) (node 0 empty
  (tip (-61182156474768)) (tip (-24618284286000)) empty empty) empty)) empty) (node
  (-12758913125267) empty empty empty (tip 5714746060485) empty) empty (node 344289918469728
  (node 0 empty (node 0 empty empty (node 0 empty (node 0 empty empty empty (tip 3530988698505)
  (tip 12649135214819)) empty (tip 2141624402931) (tip (-28351463620765))) (node 0 empty (node 0
  empty empty empty empty (tip 12649146367107)) (tip (-13877320201805)) empty (tip
  (-27867956916225))) (node 0 empty (node 0 empty empty empty (tip 3531025447393) empty) (tip
  (-16879952581658)) (tip (-1210341496079)) empty)) (node 0 empty (node 0 empty empty empty
  empty (tip (-6105582437400))) empty (node 0 empty (tip 1787348758164) (node 0 empty (tip
  (-14066021714944)) empty empty empty) empty empty) (node 0 empty (tip (-2265870195667)) (node
  0 empty (tip (-14066044509849)) empty empty empty) empty empty)) empty (node 0 empty (node 0
  empty empty (tip (-7720480379611)) empty empty) (node 0 empty (tip (-1506613693129)) empty
  empty (node 0 empty (tip (-12915123467747)) empty empty empty)) (node 0 empty empty empty
  empty (node 0 empty (tip (-12915081178015)) empty empty empty)) empty)) (tip 8239989709029)
  empty empty empty) empty) empty empty) empty empty empty)

theorem g12_eq : rect cols1 cols2 = g12 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g13 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node (-41218638368752) (node 0 empty
  (tip 29901279907902) empty (node (-45204861715996) empty (tip 8376867781846) empty empty (tip
  (-8838680251374))) empty) (node 47817434914589 empty empty empty (tip (-45356624468700))
  empty) empty (node (-104969918859478) (node 0 empty (tip 8376873067194) empty empty (tip
  (-8838700854102))) (tip 27047279254119) (tip (-17811478568752)) empty (tip (-39017230730061)))
  empty) empty empty) (node (-402194211129059) (node 0 empty (node 101063042450335 (node 0 empty
  empty empty (tip (-7044048858870)) empty) empty (node 19356495129787 empty empty empty (tip
  (-13808650357893)) empty) (tip (-123060549732434)) empty) empty (node (-344203166343551) (node
  0 empty (tip (-42010906338881)) (node 0 empty (tip (-2471801464490)) empty empty (tip
  (-1234078717950))) empty (node 1191033564729 empty (tip 64425708198) (tip (-1271549776884))
  empty empty)) (node 272660229152343 empty empty (tip (-6250812054919)) (tip (-14458229989352))
  (tip (-28604390690647))) (node (-106018157277681) (node 0 empty (tip (-2471822676220)) empty
  empty (tip (-1234077397115))) (tip 673530417494) empty (tip (-3108431139524)) (tip
  (-67361167340597))) empty (node (-387312387879101) (node 0 empty (tip 64424834415) (tip
  (-1271550660908)) empty empty) (tip (-11525353280785)) (tip (-18809998817839)) empty empty))
  empty) (node 591249891751557 (node 0 empty (node 0 empty empty empty (tip 45254776740408)
  empty) (tip 31247543838166) (node (-45201277367003) empty empty (tip 7978176806188) empty (tip
  (-12214722453084))) empty) empty (node 128364552110117 empty empty empty (tip
  (-46365707879425)) empty) (node (-430645252122450) (node 0 empty empty (tip 7978174608897)
  empty (tip (-12214725922225))) (tip (-23286140268727)) (tip 59349935346451) empty (tip
  (-34447006098764))) empty) empty (node (-1480229793439605) (node 0 empty (node 71751710048271
  empty empty (tip 5506286998189) (node 10592244240539 empty empty empty empty (tip
  (-3468102801599))) (tip (-38696008354651))) (node 0 empty (node 65636468699018 empty empty
  empty empty (tip (-4830406549528))) empty (node 0 empty (tip 9125639555184) empty empty (tip
  (-15173675938497))) (node (-77506604400806) empty (tip 8324962854552) empty empty empty))
  (node 0 empty (tip (-54120037440846)) empty empty empty) (node (-74423190317176) empty (tip
  24786755906740) (tip (-5053383581473)) (node (-13290441580843) empty (tip 976243745319) empty
  empty empty) empty)) (node 391943162586021 (node 0 empty (node 0 empty empty empty empty (tip
  12307179162393)) empty empty empty) empty empty empty empty) empty empty (node
  (-432151827194134) (node 0 empty empty empty empty (node 0 empty (tip (-17918096460690)) empty
  empty empty)) empty empty empty empty)) empty) empty empty) empty (node 173794372292737 (node
  0 empty (node 0 (node 0 empty empty empty (node 0 empty empty (tip 10592240537396) empty (tip
  (-13290439123258))) empty) empty (node 40540840809427 empty (tip 13988380904175) empty (tip
  (-107053893473632)) empty) (node (-476483315564429) empty empty (tip 46316258047310) empty
  (tip (-52200236888883))) empty) (node 0 empty empty empty (node 14375036461991 (node 0 empty
  empty empty empty (node 0 empty (tip (-17918094795363)) (tip 12307178439325) empty empty))
  (node (-117324610275142) empty empty (tip 46719422908530) (tip (-26064676137317)) empty) (node
  104350328192485 empty (tip (-59083166482452)) empty empty (tip (-442036259702))) empty (node
  5480642458210 empty (tip (-45409815430534)) (tip 42072491413207) empty empty)) empty) (node 0
  (node 0 empty (node 0 empty empty (tip 5506276361369) (node 0 empty empty empty empty (tip
  (-3468102525951))) (tip (-43749376992055))) (node 0 empty (node 65636513696210 empty empty
  empty empty (tip (-4830409277949))) empty (node 0 empty (tip 9125655797125) empty empty (tip
  (-15173686339402))) (node (-77506594108426) empty (tip 8324971628579) empty empty empty))
  empty (node 0 empty (tip 24786764793752) empty (node 0 empty (tip 976248590034) empty empty
  empty) empty)) (node 684085602713199 empty empty (tip (-119168355338530)) (tip 37628449333657)
  (tip (-357527410033377))) (node 0 empty (tip 353781476464663) empty (tip (-65429660436556))
  (tip (-419464628386802))) empty (node (-831778683703072) empty (tip 342016917076425) (tip
  (-110882560293447)) (tip (-76323393208080)) empty)) empty) (node 869745779982521 (node 0 empty
  empty (node 0 empty (node 0 empty empty empty (tip (-8881007458013)) empty) empty empty empty)
  (node 0 empty (node 0 empty empty (tip 5248367895933) empty (tip (-14141576925220))) empty
  empty (node 0 empty empty (tip 9432624975481) empty empty)) empty) empty empty (tip
  (-553381354434403)) empty) empty (node (-651088782996402) (node 0 empty (node 0 empty empty
  (node 0 empty empty empty empty (tip (-4597313570770))) (node 0 empty empty (tip
  (-12909865210626)) empty (tip (-19718119688631))) empty) (node 0 empty (node 0 empty empty
  empty empty (tip (-87443416505680))) empty (node 0 empty (tip 49761136973085) empty empty (tip
  (-49287049458984))) (node 0 empty (tip 62586100181598) empty empty empty)) empty (node 0 empty
  (node 0 empty empty (tip (-26240372995614)) empty empty) (node 0 empty (tip 23011822700281)
  empty empty empty) empty empty)) (tip 745758504337851) empty empty (tip (-309348060746340)))
  empty) empty empty) empty empty empty)

theorem g13_eq : rect cols1 cols3 = g13 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g14 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 (node 0 empty (node 0 (node 0 empty empty (tip
  17491505305593) empty empty) empty (node 39095233221555 empty empty empty (tip 12422636437558)
  empty) empty empty) (node (-73983586662540) (node 0 empty empty empty (tip 1427098227001)
  empty) (tip (-3056049595768)) empty (node 13770952673810 empty empty empty empty (tip
  1044873880016)) empty) empty empty) empty (node (-396742846821857) (node 0 empty (node
  34704903710346 empty empty empty (tip (-20437752306537)) empty) (node 9967240769134 empty
  empty empty (tip 110637211746) empty) (node (-58798639282931) empty (tip 13613227706845) empty
  empty empty) empty) (node 48189195387705 (node 0 empty empty empty (tip (-20437738859755))
  empty) empty (tip 21167503999054) (node (-61979114092231) empty empty empty empty (tip
  (-21411491803876))) empty) empty (node (-119927937073547) (node 0 empty (tip 13613214314693)
  empty empty empty) (tip 21278604568853) empty empty (tip (-18416783519340))) empty) empty
  empty) (node (-426709085248827) (node 0 empty (node 90563300817215 (node 0 empty empty empty
  (tip (-9766755365002)) empty) empty (tip 34641997755041) (node (-152836564525078) empty empty
  empty empty (tip (-19010409925263))) empty) (node 0 (node 0 empty (tip (-63027946033422))
  empty (node 8404639247673 empty (tip (-17192918351168)) empty empty (tip 1105065992206))
  empty) (node 144278192389945 empty empty empty (tip (-13450188943168)) empty) empty (node
  (-299164462463121) (node 0 empty (tip (-17192892373783)) empty empty (tip 1105063074247)) (tip
  (-34088934115287)) (tip 10606617910168) empty (node (-63183784424583) empty (tip
  (-25919511883297)) empty empty empty)) empty) (node (-204053421451060) (node 0 empty (node
  2214266540453 empty empty (tip (-3162513945018)) empty empty) empty empty (node 0 empty (tip
  885991204060) empty empty empty)) (node 171409924894480 (node 0 empty empty (tip
  (-3162510067855)) empty empty) empty (tip (-37628655272839)) (tip 1164222162350) (node
  1946064742 empty empty (tip (-2894095395481)) empty empty)) (node (-31687798308499) empty
  empty empty empty (tip (-3629633937334))) empty (node (-136344726562529) (node 0 empty (tip
  885992518449) empty empty empty) (tip 14477436571625) empty empty empty)) empty) (node
  320691113236694 (node 0 empty (node 0 empty empty empty (tip 38427652720557) empty) empty (tip
  28516328643644) empty) empty empty (node (-62079750746914) empty empty empty empty (tip
  (-7540433662240))) empty) empty (node (-1264148728861055) (node 0 empty (node 65089243353685
  empty empty (tip (-48078164394718)) (tip 16122087851976) (node 7254429293464 empty empty (tip
  (-4804565212972)) empty empty)) (node 0 empty empty empty empty (tip (-16750659906458))) (node
  0 empty (node 9950903486220 empty empty empty empty (tip (-7721960700888))) (node
  (-62033826073678) empty (tip 13627263408737) empty empty (tip (-9214245275683))) empty (node
  (-42186348658997) empty (tip 4606171637729) (tip (-11531127409031)) empty empty)) (node
  (-144242650795018) empty (tip 41556452198404) (node (-17272956477637) empty (tip
  4462287567638) empty empty empty) (tip (-16626280995264)) empty)) (node 212849439094863 (node
  0 empty (node 0 empty empty empty empty (tip 18077501084222)) (tip 10567843394616) empty
  empty) empty (tip 25594269112375) empty empty) (node (-193899451159672) (node 0 empty empty
  (node 0 empty (tip (-27916150216954)) empty empty empty) empty (tip (-16750642179879))) (node
  2947742419660 empty empty empty empty (tip (-13072602506819))) empty (tip 11590936181479) (tip
  (-42422497776755))) empty (node (-293230874795746) empty (tip (-11798954642477)) empty empty
  empty)) empty) empty empty) empty (node 133949608387104 (node 0 empty (node 0 (node 0 empty
  empty empty (node 0 empty empty (tip 16122083642659) empty (tip (-16626289518483))) empty)
  empty (node 0 empty empty empty (tip (-8135514810160)) empty) (node (-236198411307138) empty
  (tip (-14221283463092)) (tip 32450363640896) empty (node (-32283557822290) empty empty (tip
  9137940228532) empty empty)) empty) (node 0 (node 0 empty (node 0 empty empty empty (tip
  (-62033877342296)) empty) empty (node 0 empty (tip 76086758109896) empty empty (tip
  (-42186360816772))) empty) (node 236406503755667 empty empty (tip 39177236673233) (node
  (-189994111962385) empty empty empty empty (tip (-41683205913114))) empty) empty (node
  (-347870688038072) (node 0 empty empty (node 0 empty (tip (-27916165816431)) empty empty
  empty) empty (node 0 empty empty (tip 18077506753961) empty empty)) (node 152964196794957
  empty empty empty empty (tip (-8966198304920))) (node 50193939458844 empty (tip
  (-53210106433559)) empty (tip 24704168119276) (node 13383568084076 empty (tip
  (-14183091349599)) empty empty empty)) empty (node (-203149214598079) empty (tip
  (-14844675484391)) (tip 36357804493248) empty empty)) empty) (node 0 (node 0 empty (node 0
  empty empty (tip (-58646054270346)) empty (node (-10018541288120) empty empty (tip
  (-4804571641417)) empty empty)) empty (node 0 empty (node 0 empty empty empty empty (tip
  (-7721957640974))) (node 0 empty (tip 13627254357994) empty empty (tip (-9214246171140)))
  empty (node 0 empty (tip 4606164852048) (tip (-11531140563118)) empty empty)) (node 0 empty
  (tip 41556446212516) (node 0 empty (tip 4462280117833) empty empty empty) empty empty)) (node
  367598662610521 empty empty (tip (-182966160561148)) (tip 38772753656188) (node
  (-27514065825972) empty empty (tip (-42348510244267)) empty empty)) (node 0 empty (tip
  15825113758910) empty empty (tip (-33704901792668))) empty (node (-90630325707267) empty (node
  113369232979420 empty empty (tip 1578640380225) empty empty) (tip (-17986167042058)) (tip
  (-12452328475547)) empty)) empty) (node 816857897317374 (node 0 empty (node 0 empty empty
  (node 0 empty empty empty (tip (-6424667231590)) empty) (node 0 empty empty (tip
  2194544262828) empty (tip (-6047136735242))) empty) empty (node 0 empty empty empty empty
  (node 0 empty empty (tip (-1619386930542)) empty empty)) empty) empty (tip 159203025246590)
  (node (-237978301696487) empty empty empty empty (tip (-77678330391403))) empty) empty (node
  117116479422480 (node 0 empty (node 0 empty empty empty (node 0 empty empty (tip
  (-10110230189966)) empty (tip (-4224000900650))) (node 0 empty empty (tip (-19028257856600))
  empty empty)) (node 0 empty empty empty (node 0 empty empty empty empty (tip
  (-6089952382842))) empty) (node 0 empty (node 0 empty empty (node 11480061244374 empty empty
  empty empty (tip (-3356735963263))) empty (tip (-54998978854512))) (node 0 empty (tip
  25678408776217) empty empty (node (-34264919696289) empty (tip (-1076495378336)) empty empty
  empty)) empty (node 0 empty (tip (-3146215995679)) (node 0 empty (tip (-6458875587432)) empty
  empty empty) empty empty)) (node 0 empty (node 0 empty empty (node 1656827162474 empty empty
  empty (tip (-4408072320870)) empty) empty empty) (node 0 empty (tip 12979032542154) empty
  empty empty) empty empty)) (tip 322516779344238) empty empty (tip (-14382106344660))) empty)
  empty empty) empty empty empty)

theorem g14_eq : rect cols1 cols4 = g14 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g15 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 231840633953329 (node 0 empty empty (node
  (-112428037975592) empty (tip 21190427726420) empty (tip 16074026440478) empty) empty empty)
  empty (node (-560652051561055) (node 0 empty (node 10585841033272 empty empty (tip
  (-1586784311212)) (tip (-1477929499577)) empty) empty (node 8731383746162 empty empty (tip
  (-1586793040744)) empty (tip (-6274906652996))) empty) empty empty (node (-189352995764178)
  empty (node 32311272293222 empty empty empty empty (tip (-21411489718805))) (tip
  (-9355229839306)) empty (node (-66860521510518) empty (tip 12229453781121) empty empty empty))
  empty) empty empty) (node 0 (node 0 empty (node (-153690830384731) (node 0 empty empty (tip
  525789709181) (node 9106995313912 empty (tip (-2463777705558)) (tip (-8108746708767)) empty
  empty) empty) empty (tip 8606439580087) (node (-60582064309364) empty empty (tip
  (-2855949934068)) empty (tip (-11473770288195))) empty) (node 0 (node 0 empty (node
  (-337376075015) empty empty (tip (-8485887)) (tip (-606576189798)) empty) empty (node
  (-2048794325174) empty empty (tip (-8469583)) empty (tip (-630735848703))) empty) (node
  (-123855585059385) empty empty (tip (-10239742726635)) (node (-37456282503435) empty empty
  empty empty (tip (-7373261730817))) empty) empty (node (-70951581585038) empty (node
  (-67433577095685) empty empty empty empty (tip (-7373257237223))) empty empty (node
  (-15623729292879) empty (tip (-25919515620421)) empty empty empty)) empty) (node 0 empty (node
  (-6337256921800) empty empty (tip (-114581939058)) empty (tip (-8455444827609))) (node
  (-43167823702136) empty (tip 2638314492937) empty (tip (-2709975616879)) (node (-628175768826)
  empty (tip 1052781462789) empty empty empty)) empty (node (-41327928746513) empty (node
  (-2436682818597) empty empty (tip (-2894096385789)) empty empty) (node (-9399690101996) empty
  (tip 1052783366921) empty empty empty) empty empty)) empty) (node 447026665063438 (node 0
  empty (node 0 empty empty (tip 16061672103626) empty empty) empty (tip (-397555642058)) empty)
  empty (tip 19831055656839) (node (-361465285988984) empty empty empty empty (tip
  (-100613508030654))) empty) empty (node (-913107690282663) (node 0 empty (node
  (-9739056974361) empty empty empty (tip 5999592009734) (tip (-9781995723193))) (node 0 empty
  empty empty (tip 5999589924120) (tip (-14570940391449))) (node 0 empty empty (tip
  6716097370669) empty empty) (tip (-27164454100687))) (node 183427986861695 empty empty (node 0
  empty empty empty empty (tip (-13072627525236))) empty (node (-152868391327227) empty empty
  (tip 10597245119750) empty empty)) empty empty (node (-205010350685595) empty (node
  (-19159625551642) empty empty (tip 10597248690776) empty empty) (tip 30433901041319) (tip
  (-8717335553789)) empty)) empty) empty empty) empty (node (-1180785891104935) (node 0 empty
  (node 0 (node 0 empty (node 0 empty empty (node 5561344597173 empty empty empty (tip
  5680648016454) empty) (node 21851527964111 empty empty (tip 5680644057654) empty empty) empty)
  empty (node 0 empty (tip 8807771667480) (node 25329576189030 empty (tip 3093335865561) empty
  empty (tip 887849835561)) empty (node 14205836944560 empty (tip 3093336094689) (tip
  887843651301) empty empty)) empty) empty (node 80529999487747 (node 0 empty empty (node 0
  empty (tip (-4817445626930)) empty empty empty) empty empty) (tip 16001591338574) empty (node
  (-67762765744875) empty empty empty empty (tip (-18716476325882))) empty) (node
  (-338933211152455) (node 0 empty empty empty (node 0 empty (tip (-4817446884394)) empty empty
  empty) empty) empty (node 35682119563112 empty empty empty empty (tip (-18716487912911)))
  empty (node (-35798200628041) empty empty (tip 9137902544815) empty empty)) empty) (node 0
  (node 0 empty (node 0 empty empty empty (tip (-30130175462314)) empty) empty (node 0 empty
  (tip (-21467199154496)) empty empty (tip (-5448744175887))) empty) (node (-46460679614838)
  (node 0 empty empty (node 0 empty empty empty (tip (-4870210449892)) empty) (node 0 empty
  empty empty empty (tip (-485283939119))) empty) empty (tip 12967717083715) (node
  (-183588970338541) empty empty empty empty (tip (-53728117217238))) empty) empty (node
  (-337245516316093) empty (node 118677140850081 empty empty (tip 55552683520153) (tip
  (-16042781936603)) (node (-88855476842893) empty empty (tip 17306556151159) empty empty)) (tip
  (-42363139232258)) empty (node (-244324522444319) empty (node 22644543107477 empty empty (tip
  17306573223918) empty empty) (node 0 empty (tip (-14183092371333)) empty empty empty) empty
  empty)) empty) (node 0 (node 0 empty (node 0 empty empty (node (-39336812777208) empty empty
  empty (tip (-1991817055195)) (tip (-216178479509))) empty (node (-19256598840888) empty empty
  (tip (-6765290635830)) (tip (-539979892307)) empty)) empty (node 0 empty empty (node 0 empty
  empty empty empty (tip (-3248036977876))) empty (node 0 empty empty (tip (-7685452710240))
  empty empty)) empty) (node 0 empty empty (node 25116356924427 empty empty empty empty (tip
  (-18690174949794))) empty (node 0 empty empty (tip 1578654773839) empty empty)) (node 0 empty
  (node 131270631387047 empty empty empty empty (tip (-18690193579807))) empty (tip
  (-38400151366996)) (node (-66169885233955) empty (tip 46726804972380) empty empty empty))
  empty (node (-34114118244571) empty (node 0 empty empty (tip (-42348556745983)) empty empty)
  (node (-173678091111691) empty (tip 46726803313512) empty empty empty) empty empty)) empty)
  (node 0 (node 0 empty (node 0 empty empty empty (node 0 empty empty (tip 11004128273688) empty
  (tip (-10998525771225))) empty) (node 0 empty empty empty (node 0 empty empty empty empty (tip
  (-6444671890096))) empty) empty empty) empty empty (tip (-76499017428775)) empty) empty (node
  (-817693342675522) (node 0 empty (node 0 empty empty (node 0 empty empty empty empty (tip
  (-19531311104614))) empty empty) (node 0 empty (node 0 empty empty empty empty (tip
  (-3718798822625))) empty empty (node 0 empty (tip 17278829491450) empty empty empty)) (node 0
  empty (node 0 empty empty (node (-40267233614334) empty empty empty empty (tip
  (-13993789421805))) empty (node (-40816739007702) empty empty (tip (-12258785588535)) empty
  empty)) (node 0 empty (node 4085064188887 empty empty empty empty (tip (-17350540693594)))
  empty empty (node (-27964449325436) empty (tip 3293399871977) empty empty empty)) empty (node
  0 empty (node 36444441061743 empty empty (tip (-12258796544713)) empty empty) (node 0 empty
  (tip 8675769832544) empty empty empty) empty empty)) (node 0 empty empty (node 0 empty (node 0
  empty empty empty (tip (-4408082562931)) empty) empty (node 0 empty (tip 8815580215857) empty
  empty empty) empty) (node 0 empty empty (node 0 empty (tip 8815585684714) empty empty empty)
  empty empty) empty)) (node 492791052676465 empty empty empty empty (tip (-77678412837837)))
  empty empty (node (-417974497780846) empty (tip 327576001154333) empty empty empty)) empty)
  empty empty) empty empty empty)

theorem g15_eq : rect cols1 cols5 = g15 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g16 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 (node 0 empty (node 6231557216481 (node 0 empty
  empty (tip (-2537716850598)) empty empty) empty (node 109359057007216 empty empty empty (tip
  1964914184271) empty) empty empty) (node 0 (node 0 empty (tip (-6589875355934)) empty empty
  empty) (tip 24493618389831) empty (node (-9815048095133) empty (tip 15613776931557) empty
  empty (tip (-13143686354738))) empty) empty empty) empty (node (-449659254837847) (node 0
  empty (tip 10595241328173) (node (-825873603998) empty (tip (-30183026206879)) empty (tip
  3147672433745) empty) (node 19187572206071 empty empty (tip (-1586794928234)) empty empty)
  empty) (node 110544000100874 (node 0 empty empty (tip (-1586784284223)) (tip (-1477909307833))
  empty) empty (node 12224829228668 empty empty empty (tip 3147648762861) empty) (node
  34564539724774 empty empty (tip (-3173584698610)) empty (tip (-3536249114663))) empty) empty
  (node (-74044454803189) (node 0 empty empty empty empty (tip (-6274917431794))) (tip
  21190405851638) empty empty (tip 65789260968095)) empty) empty empty) (node 0 (node 0 empty
  (node 0 (node 0 empty (node 0 empty empty (tip 3478793103148) (tip (-5297060786091)) empty)
  (node 0 empty (tip (-1231903634984)) empty empty empty) empty empty) empty empty (node
  (-29207223922119) (node 0 empty (tip (-1231879435930)) (tip (-8108743383633)) empty empty)
  (node 23421944216969 empty empty (tip 3478743065021) empty empty) (node (-13534800033993)
  empty (tip (-1231892366917)) empty empty empty) empty (node (-6053872808088) empty (tip
  (-1231897976618)) (tip 660493621329) empty empty)) empty) (node 0 (node 0 empty empty (node 0
  empty (tip (-2565008257063)) empty (tip 34513250) empty) (node 0 empty empty (tip (-10577828))
  empty empty) empty) (node 2622581069928 (node 0 empty empty (tip (-8161460)) (tip
  (-606575412018)) empty) empty (node 2091918307977 empty empty empty (tip 31540965) empty)
  (node (-1157524097465) empty empty (tip (-18280479)) empty (tip (-135047543413))) empty) empty
  (node (-1408442292427) (node 0 empty empty empty empty (tip (-630737524115))) empty empty
  empty empty) empty) empty empty) (node 0 (node 0 empty (node 0 empty empty (tip
  13106310579875) (node 600143268386 empty empty (tip 5680645614096) empty empty) empty) empty
  (node 0 empty (tip 4403901962247) (node 14205836040342 empty (tip 2044295705317) empty empty
  empty) empty (node 0 empty (tip 1049051642573) (tip 887845116460) empty empty)) empty) empty
  (node 21517538439664 (node 0 empty empty (node 0 empty (tip (-4817447714378)) empty empty
  empty) (tip 5999596381709) empty) empty empty empty empty) empty empty) empty (node 0 (node 0
  empty (node 0 empty empty (node (-39336770662152) empty empty empty (tip (-1991815562406))
  (tip (-216181729855))) (tip 11123740770581) (node (-19256637921655) empty empty (tip
  (-6765294485186)) (tip (-539976498030)) empty)) empty (node 0 empty (tip (-21467194452665))
  (node (-47480615327090) empty empty empty empty (tip (-3248044677446))) empty (node
  (-16774782867464) empty empty (tip (-7685447881215)) empty empty)) (node 0 empty empty empty
  (tip 5999587932296) empty)) (node 996923974994 (node 0 empty empty empty empty (tip
  (-9782010665192))) empty empty empty empty) (node (-51109920595798) (node 0 empty empty (node
  0 empty empty empty (tip (-4870204179147)) empty) empty (tip (-14570920808822))) (node
  5934030635176 empty empty empty (tip 5999598347551) (tip (-13912488794709))) empty (node
  32884058564684 empty empty empty empty (tip (-11325992683354))) (node (-23937958514596) empty
  empty empty (tip 5999589938916) empty)) empty (node (-34114185350835) (node 0 empty empty
  empty empty (node 0 empty empty empty (tip (-485287784257)) empty)) empty empty empty empty))
  empty) empty empty) empty (node 0 (node 0 empty (node 0 (node 0 empty (node 0 empty empty (tip
  39276507864324) (node 46321119242807 empty empty empty empty (tip 5680648020652)) empty) (node
  0 empty (tip 4403878947245) empty (node 14205822001477 empty (tip 3093335213137) empty empty
  (tip 887839865788)) empty) empty empty) empty empty (node (-231164728640276) (node 0 empty
  empty empty (node 0 empty (tip (-4817457236833)) empty empty empty) empty) (node
  43321334320836 empty empty (tip 31131344903936) empty empty) (node (-469428774386) empty (tip
  4403896889341) empty empty empty) empty (node (-27538043530581) empty (tip 4403860011337) (tip
  40364716270750) empty empty)) empty) (node 0 (node 0 empty (node 0 empty empty empty (node
  (-20214439624182) empty empty (tip 7945940510226) empty (tip (-7508316200046))) empty) (node 0
  empty (tip (-85294971299792)) empty (node 22214709871777 empty (tip (-11294944978649)) empty
  empty (tip (-4136503))) empty) (node 0 empty (node (-70341893567157) empty empty (tip
  11126929057700) empty empty) empty empty (node 0 empty (tip (-13004403215019)) (tip
  9283409801132) empty empty)) empty) (node (-38764933765543) (node 0 empty (node 0 empty empty
  (tip (-21705437991550)) (tip (-7289531633581)) empty) empty empty empty) empty (node
  139983654193186 empty (node (-8589904598778) empty empty empty (tip (-7289538321481)) empty)
  empty (node (-14860128754527) empty (tip (-9634900055220)) empty empty (tip
  (-12952147451369))) empty) (node (-15691129295529) empty empty (tip 26212620237341) empty (tip
  (-26373195279821))) empty) empty (node (-146910074417672) empty (node (-42798941546984) empty
  empty (tip 600130272431) empty (tip 10536681563844)) (node 15301270062793 empty (tip
  (-20662687365441)) empty empty (tip 5799677183759)) empty (node 12988823899371 empty (tip
  (-15563114800389)) (tip 600131062478) empty empty)) empty) (node 0 empty (node 159153993827220
  empty empty (node (-82619051263653) empty empty empty (tip 14205821021367) empty) (node
  70685787804790 empty empty (tip (-20214436251948)) empty empty) (node 18830086569872 empty
  empty (tip (-29317802521631)) (tip 14205855033130) empty)) empty empty (node (-141391343834)
  empty (tip 26794997986278) (tip (-50795175220343)) empty empty)) empty) (node 567083336983642
  (node 0 empty (node 0 empty empty empty (node 0 empty empty (tip 18905046337847) empty empty)
  empty) empty (node 0 empty empty (node 0 empty (tip 13254099926597) empty empty empty) empty
  (node 0 empty (tip 15547357627395) (tip 3082917803091) empty empty)) empty) empty (node
  95978816986820 empty empty empty (tip (-54375873002773)) empty) (node 11288261164862 empty
  empty (tip 43035130579246) empty (tip (-99843976327439))) empty) empty (node 53512317279567
  (node 0 empty (node 0 empty empty (node 0 empty (node 0 empty empty empty (tip 4208370141845)
  empty) empty (node (-5148190822007) empty (tip 2044297505118) empty empty empty) (node
  (-3552514476751) empty (tip 2044284967275) empty (tip 5010171142013) empty)) empty (node 0
  empty (node 0 empty empty empty (tip 3737528255124) empty) (node (-11472966466627) empty (tip
  1049039102718) empty (tip 5097403607068) empty) (node (-8526180227858) empty (tip
  1049047819174) empty empty empty) empty)) empty (node 0 empty (node 0 empty empty (node
  723567231121 empty empty empty (tip 5680651415570) (tip 438268229539)) (node 0 empty empty
  empty empty (tip 6092357)) (node (-1704268444726) empty empty empty (tip 5680646107258)
  empty)) empty empty empty) (node 0 empty (node 0 empty empty (node 2993795086670 empty empty
  empty (tip (-6414948428723)) (tip 887855469590)) (node 0 empty empty empty empty (tip
  887837850157)) (node 0 empty empty empty (tip (-7508312687279)) empty)) empty empty empty))
  empty empty empty empty) empty) empty empty) empty empty empty)

theorem g16_eq : rect cols1 cols6 = g16 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g17 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node (-98542944131731) (node 0 empty
  (tip 21190402714617) empty empty empty) (node 92795815283159 empty empty empty (tip
  191233778937766) empty) empty (node (-198004794238615) (node 0 empty empty (tip
  (-3173587968978)) empty empty) (node 61754917120691 empty empty (tip (-3173578019351)) empty
  (tip (-3536256053754))) (node 1536221279606 empty (tip (-26079520121159)) empty empty (tip
  3147667495998)) empty (node 60579015732737 empty empty (tip (-3173578181411)) empty empty))
  empty) empty empty) (node 0 (node 0 empty (node 0 empty empty (node (-33071485129553) (node 0
  empty (tip (-1231890676577)) empty empty empty) (node 6775289807673 empty empty empty (tip
  (-5296989773114)) empty) empty (node (-6101028482171) empty (tip (-2463789569098)) empty empty
  empty) empty) (node 0 (node 0 empty (tip (-1231906208992)) empty empty empty) (node
  (-1733029368197) empty empty (tip 3478770917436) empty (tip (-5297047199439))) (node
  (-15107395887819) empty (tip (-1231900081520)) empty empty empty) empty (node 9625484014506
  empty (tip (-1231884892140)) (tip 660511437361) empty empty)) empty) (node 0 empty empty empty
  (node (-2377592009409) (node 0 empty empty (tip (-19047411)) empty empty) (node 1419644691413
  empty empty (tip (-18332540)) empty (tip (-135043713957))) (node 187850313950 empty (tip
  (-5130017569763)) empty empty (tip 32888386)) empty (node (-544751569161) empty empty (tip
  (-19439522)) empty empty)) empty) empty empty) (node 0 (node 0 empty (node 0 empty empty (node
  600127187616 empty empty empty (tip 5680646245140) empty) (node 26812729800821 empty empty
  empty empty (tip 5680649791966)) empty) (node 0 empty (tip 4403909525352) empty (node
  14205824927623 empty (tip 3093349261826) empty empty (tip 887834120303)) empty) (node 0 empty
  (tip 4403848584085) (node 0 empty (tip 1049035653843) empty empty (tip 887855581046)) empty
  (node 14205834018414 empty (tip 2044282137421) empty empty empty)) empty) empty empty (node
  43035103664395 (node 0 empty empty (tip 5999590927543) (node 0 empty (tip (-9634904121227))
  empty empty empty) (tip 5999589014487)) empty empty empty empty) empty) empty (node 0 empty
  (node 0 empty empty (node 19817185114933 empty empty empty (tip 5999590050593) (tip
  (-13912485497927))) (node 16816624898099 empty empty (tip (-17350509694816)) empty (tip
  (-11325984888323))) (node (-20150954006351) empty empty empty (tip 5999580338012) empty))
  empty empty (node (-30813405774354) empty (node 0 empty empty empty (tip 5999594236715) empty)
  (node 7322703466129 empty empty empty (tip 5999586856904) empty) (node 14862849396708 empty
  empty (tip (-17350479111893)) empty empty) empty)) empty) empty empty) empty (node 0 (node 0
  empty (node 0 empty empty (node (-45062375919966) empty (node 30809274702759 empty empty empty
  (tip 40759898421772) empty) empty (node (-41815812536575) empty (tip 8807734312681) empty
  empty empty) empty) (node (-45018791500566) empty (node 24673519528448 empty empty (tip
  31131372970394) empty (tip 40759883609471)) (node (-46904816481662) empty (tip 4403900367034)
  empty empty empty) empty (node (-43186790572928) empty (tip 4403911983453) (tip
  40364761074850) empty empty)) empty) (node 0 empty (node (-55547621613375) empty empty (node
  (-8984615507666) empty empty empty (tip 39035663102532) empty) (node (-12609964426619) empty
  (node (-30711526496005) empty empty (tip (-43410900803692)) empty (tip (-7289530251026)))
  (node 33046036330862 empty (tip (-9634893133340)) empty empty (tip (-12952147758996))) empty
  (node 10962257910332 empty (tip (-9634910846290)) empty empty empty)) empty) empty (node
  (-43698660862584) empty (node 34297744032763 empty empty (tip 26812726925609) empty (tip
  (-26373184483320))) (node 76571828991535 empty (tip (-149927349061509)) empty empty (tip
  16414978053712)) empty (node (-40673993557791) empty (tip (-15563108187449)) (tip
  26812721767148) empty empty)) empty) (node 0 empty empty (node 0 empty (node 24281754783378
  empty empty empty (tip 14205831583888) empty) empty (node 36977825670817 empty (tip
  (-70341923236191)) empty empty empty) (node 0 empty empty empty (tip 14205841399022) empty))
  empty (node 0 empty (node 56899220826668 empty empty (tip (-29317788007397)) (tip
  14205823678188) empty) (node (-24547254845264) empty empty empty (tip 14205799727770) empty)
  (node 35852044944507 empty (tip (-70341946388535)) (tip (-20214432790383)) empty empty)
  empty)) empty) (node 0 (node 0 empty (node 0 empty empty (node 0 empty empty empty (tip
  16404633232859) empty) (node 0 empty empty empty empty (tip 14699827048531)) empty) (node 0
  empty empty empty (node 0 empty (tip 17688471625235) empty empty (tip (-4768816052553)))
  empty) (node 0 empty empty (node 0 empty (tip 5992122805385) empty empty (tip 1296493166801))
  empty (node 0 empty (tip 8492058361569) empty empty empty)) empty) empty empty (tip
  106874556349227) empty) empty (node (-17470018390059) (node 0 empty (node 0 empty empty (node
  0 empty (node 0 empty empty empty (tip 3737541099924) (tip 9283428124378)) empty (node
  (-10493423723507) empty (tip 1049045862309) empty empty empty) (node (-6668693191779) empty
  (tip 1049051317447) empty (tip 5097413701173) empty)) (node 0 empty (node 0 empty empty (tip
  11126987540188) empty (tip 9283450554756)) (node (-7518751584838) empty (tip 3093328235329)
  empty empty empty) empty (node (-8655577770099) empty (tip 3093324060210) empty empty empty))
  (node 0 empty (node 0 empty empty (tip 11126927857882) (tip 4208377948652) empty) (node
  (-4754221965541) empty (tip 2044298802305) empty (tip 5010169332297) empty) (node
  (-7807626541240) empty (tip 2044300767846) empty empty empty) empty)) (node 0 empty empty
  empty empty (node 0 empty (tip 5980147344709) empty empty empty)) (node 0 empty empty (node 0
  empty (node 4610025850696 empty empty empty (tip 5680646993173) (tip 438274652381)) empty
  (node 0 empty (tip (-11294947660834)) empty empty (tip (-604460))) (node (-1207630540469)
  empty empty empty (tip 5680644397511) empty)) empty (node 0 empty (node 1113027450420 empty
  empty empty (tip 5680643193032) empty) (node 0 empty empty empty (tip 5680649125878) empty)
  (node 0 empty (tip (-11294967085841)) empty empty empty) empty)) (node 0 empty empty (node 0
  empty (node 5295407666350 empty empty empty (tip (-6414931806649)) (tip 887838347432)) empty
  (node 0 empty empty empty empty (tip 887827169096)) (node 0 empty (tip (-13004379929145))
  empty (tip (-7508317078208)) empty)) (node 0 empty (node 0 empty empty empty empty (tip
  887850216930)) (node 0 empty empty empty empty (tip 887850655464)) empty (node 0 empty (tip
  (-13004486691808)) empty empty empty)) empty)) (node 270513351882927 empty empty (tip
  43035114429468) empty (tip (-56809016970686))) (node 0 empty (tip (-354500227031764)) empty
  empty (tip (-54375873409404))) empty (tip (-29768456260907))) empty) empty empty) empty empty
  empty)

theorem g17_eq : rect cols1 cols7 = g17 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g22 : Table :=
  (node 874821629820364 empty (node 169057173159560 (node 0 empty (node 255780300693564 (node 0
  empty empty (tip (-11127501569154)) empty empty) empty (node (-428079311642) empty empty empty
  (tip 27448937013038) empty) empty empty) (node (-15328427791732) (node 0 empty (node
  54829051602868 empty empty empty (tip (-5880059778510)) empty) (node 0 empty (tip
  53000834128580) empty empty empty) (node (-6814206818608) empty empty (tip (-5880057578628))
  empty empty) empty) (node 276120310475344 (node 0 empty empty empty (tip (-5880061352754))
  empty) empty (tip (-2934302090494)) (node 11066112082356 empty empty (tip 11429502468312)
  empty empty) empty) empty (node 38303715313014 empty (tip (-10739714558550)) (tip
  (-20243716300242)) empty (node 27448891005646 empty (tip 16479940024442) (tip 11429487633402)
  empty empty)) empty) empty empty) empty (node 201010380559092 (node 0 empty (node 0 empty
  empty (tip (-2934296377208)) (node (-9177598605998) empty empty (tip 11429517217788) empty
  empty) empty) (node 0 empty (tip 34992497727980) empty (node 12774238774540 empty (tip
  16479975831068) empty empty empty) empty) (node 0 empty (tip 40295839969238) empty empty (node
  0 empty (tip 16479946911888) (tip 11429502383060) empty empty)) empty) (node 605465057909096
  empty empty (tip 24392905831930) (node 11592034952420 empty empty (tip 15859190598962) empty
  (tip 20394487620384)) empty) empty (node 109269913272402 empty (node (-196586048060776) empty
  empty empty empty (tip 15859249856480)) empty empty (node 42550272748082 empty (tip
  (-87562987294938)) (node 0 empty (tip 51068761507628) empty empty empty) empty empty)) empty)
  empty empty) empty empty empty)

theorem g22_eq : rect cols2 cols2 = g22 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g23 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 0 (node 0 empty empty (node 0
  empty empty empty (tip 19589674038600) empty) (node 8174197927944 empty empty empty empty (tip
  20226788050228)) empty) empty (node 16708196080612 (node 0 empty empty empty (tip
  19589667597567) empty) (node 0 empty empty empty (tip 45254742753530) empty) empty (tip
  (-15908629339539)) empty) (node (-144461165087733) (node 0 empty empty empty empty (tip
  20226815579750)) (node 0 empty empty empty empty (tip 45254803365966)) (tip 2136551961484)
  empty (tip (-24442457198583))) empty) empty (node 63839567804500 (node 0 empty (node
  61128357864006 empty empty (tip 11737907265154) empty (tip (-34066505611811))) (node 0 empty
  (tip (-333680734248)) empty empty empty) empty (node (-40312864669197) empty (tip
  11616801943212) (tip (-4922843977189)) empty empty)) (node 366369317692572 (node 0 empty empty
  (tip 11737906461595) (node 0 empty empty empty empty (tip 3736911373784)) (node
  (-38989348430413) empty empty (tip 8280318432524) empty empty)) empty (node 26423480187941
  empty (node 0 empty empty empty empty (tip 12307185946518)) empty empty (tip
  (-6715042182657))) (node 31474029251159 (node 0 empty empty empty empty (tip 3736911457667))
  (node 0 empty empty empty empty (tip 12307184470724)) (tip 10423941108812) empty (tip
  (-11640531631787))) (node (-52992813596434) (node 0 empty empty (tip 8280324614234) empty
  empty) empty (tip 7534525376286) (tip 512662820157) empty)) (node 75358715613117 (node 0 empty
  (tip (-333663563263)) empty empty (node 0 empty (tip (-3926233662865)) empty (tip
  3736913460326) empty)) (node 108975797826441 empty empty (tip (-2994583690337)) (tip
  24393456974245) empty) empty (node 51532888012117 empty (tip (-64389355244690)) empty empty
  (tip 6400986368962)) (node (-15403769904235) (node 0 empty (tip (-3926231362787)) empty empty
  empty) (tip (-7603418361058)) empty (tip 21145363522065) empty)) empty (node (-13205969164128)
  (node 0 empty (node 11616815263988 empty empty (tip (-14665614427741)) (tip 8280321678171)
  empty) empty (node 0 empty (tip (-3926235053982)) empty empty empty) empty) (node
  179622980248047 (node 0 empty empty (tip (-7332808187352)) empty empty) empty (tip
  (-18883638104790)) (tip 15248873904246) empty) (node (-10734833679285) empty (tip
  16069034785822) empty (tip 18063216041136) (node (-11266598902765) empty (tip
  (-17918093390045)) empty empty empty)) (node 9091380613261 empty (tip (-37470374628943)) (tip
  (-26327651431914)) empty (node 0 empty (tip (-17918081727154)) empty empty empty)) empty))
  empty) empty empty) empty (node 0 (node 0 empty (node 0 empty empty empty (tip 41266739909422)
  empty) empty (node 0 empty (node 0 (node 0 empty empty empty (node 0 empty empty empty empty
  (tip 3736913376448)) (node 0 empty empty (tip 8280315496458) empty empty)) empty (node
  9286720487905 empty (node 0 empty empty empty empty (tip 12307185223444)) empty empty (tip
  (-6715046742017))) (node 5471601936284 empty (node 0 empty empty empty empty (tip
  12307183747627)) (tip 10423943894284) empty (tip (-11640533204058))) (node (-40673778499575)
  empty empty (tip 7534526695263) (tip 512662927886) empty)) (node 0 (node 0 empty empty empty
  empty (node 0 empty (tip (-3926237354062)) empty empty empty)) (node (-13225169857410) empty
  empty (tip (-2994593439794)) (tip 24393467185890) empty) empty (node 51532899130607 empty (tip
  (-10269409784768)) empty empty (tip 6400983853758)) (node 20786668239630 empty (tip
  (-7603430011157)) empty (tip 21145373773809) empty)) empty (node (-736344847935) (node 0 empty
  (node 0 empty empty (tip (-7332806240401)) empty empty) empty empty empty) (node
  63446200505910 empty empty (tip (-18883653265014)) (tip 15248859185628) empty) (node
  (-34145593556197) empty (tip 16069028693346) empty (tip 18063187983509) (node
  (-11266589150217) empty (tip (-17918091724677)) empty empty empty)) (node 33083526718048 empty
  (tip 16649680486880) (tip (-26327667459541)) empty (node 0 empty (tip (-17918080061824)) empty
  empty empty)) empty)) empty) (node 80553509732239 empty empty (node 57532099378167 empty (node
  0 empty empty empty (tip 104350263408633) empty) empty (tip (-8038489563558)) empty) (node
  (-161897990974883) empty (node 821797520943 empty empty (tip 35569899102708) (node 0 empty
  empty (tip (-26064632955963)) empty empty) (tip 90918762371705)) (node 177416985142171 empty
  (tip 753446733586) empty empty (tip (-2753733071352))) empty (node (-28342053862182) empty
  empty (tip 32395912331647) (node 0 empty empty (tip (-26064684829059)) empty empty) empty))
  empty) empty (node 223505896336888 empty (node 609913395275486 empty empty (node
  (-138606151869227) empty (node 0 empty empty empty empty (tip 42072467880435)) empty (tip
  3869045145448) (tip (-12398872187354))) (node 0 empty (node 0 empty empty (tip 46719366406786)
  empty (tip 42072443781376)) (tip (-5965608130501)) empty (tip 6019145075156)) (node
  (-6958494986052) empty (node 0 empty empty (tip 46719435380161) empty empty) (tip
  (-788932606632)) (tip 6382460220179) empty)) (node 0 empty (node 423419391344053 empty empty
  (node 0 empty empty empty empty (tip (-442049493332))) empty (tip 12263681847566)) empty (node
  0 empty (tip (-43488802891898)) (node 0 empty (tip (-59083091644374)) empty empty (tip
  (-442030317724))) empty (node (-1297167435097) empty (tip (-45409752675115)) empty empty
  empty)) (node 52334119509108 empty (tip 7286388587840) (node 0 empty (tip (-59083165133067))
  empty empty empty) (node 0 empty (tip (-45409839412229)) empty empty empty) empty)) empty
  (node 219708317117570 empty (node 364687970618485 empty empty (tip 18687465994926) empty
  empty) (node 0 empty (tip 52128363486101) empty empty empty) empty empty)) empty) empty empty)
  empty empty empty)

theorem g23_eq : rect cols2 cols3 = g23 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g24 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node 0 (node 0 empty (tip
  (-5474211416265)) empty (node (-11801098666312) empty (tip (-2911031741325)) empty empty (tip
  (-4164976276556))) empty) (node (-14773288265989) empty empty (node 0 empty empty empty (tip
  110651964701) empty) (tip (-8486099768013)) empty) empty (node (-34429035161725) (node 0 empty
  (tip (-2911031597948)) empty empty (tip (-4164977844000))) (tip (-33159067658157)) (node 0
  empty empty empty empty (tip 110624323030)) empty (tip (-7900342000803))) empty) empty empty)
  (node 0 empty (node (-30418788767961) (node 0 empty empty (node 25593668622706 empty empty
  empty (tip (-10443136368401)) empty) (node (-57691914439674) empty empty (tip 26025999121527)
  empty (tip 18131239108414)) empty) empty (node 84660900585457 (node 0 empty empty empty (tip
  (-10443122104348)) empty) (node 10684086538101 empty empty empty (tip 38427700700618) empty)
  empty (node (-44105514282474) empty empty empty empty (tip (-4203599440225))) empty) (node
  (-142706796311300) (node 0 empty empty (tip 26026036438782) empty (tip 18131234188143)) (node
  0 empty empty empty empty (tip 38427620773291)) (tip 42161649171969) empty (tip
  (-40048357417981))) empty) empty (node 97969309759434 (node 0 empty (node 80291989631166 empty
  empty (tip (-12805832059203)) empty empty) (node 0 empty (tip 26194369306464) empty empty
  empty) empty (node 0 empty (tip (-4808840074894)) (tip (-9905843583228)) empty empty)) (node
  324945985383898 (node 0 empty empty (node (-12805836417478) empty empty empty empty (tip
  9455407410511)) (node 0 empty empty (tip (-4073180560265)) empty empty) (node (-9905843727641)
  empty empty empty (tip 11407078143561) empty)) empty (node 54250528887171 (node 0 empty empty
  empty empty (tip 9455406199917)) (node 0 empty empty empty empty (tip 18077488952640)) empty
  (tip 7203549058495) (tip (-16556022534755))) (node 47252874015215 (node 0 empty empty (tip
  (-4073176716451)) empty empty) (node 8701412610649 empty empty empty empty (tip
  18077513891420)) (tip (-8806348116782)) empty (node (-10687903062306) empty empty (tip
  (-2252567021185)) empty empty)) (node (-39262569300188) (node 0 empty empty empty (tip
  5703541274614) empty) empty (tip 1343674464530) (tip 10203138623100) empty)) (node
  (-7608356332606) (node 0 empty (node 26194340607848 empty empty empty (tip (-4073183835046))
  empty) empty empty (node 0 empty (tip (-4193206631051)) empty empty empty)) (node
  279663157363925 empty empty empty (tip 14739207899049) (tip (-1444672789475))) empty (node
  (-10758734752169) empty (tip (-36463914226340)) (node 0 empty (tip (-27916148082680)) empty
  empty empty) empty empty) (node (-1207242833300) (node 0 empty (tip (-4193201256793)) empty
  empty empty) (tip 58307226511564) (node 0 empty (tip (-27916118172283)) empty empty empty)
  (tip 2017195052255) empty)) empty (node 65978831074149 (node 0 empty (tip (-4808819428039))
  (node 0 empty empty empty (tip 9455405802918) empty) (node 0 empty (tip (-4193194436938))
  empty empty empty) empty) (tip 101541481312498) (node (-1120128849173) empty (tip
  8419514392628) empty (tip 19009992743091) empty) (node 47678378756300 empty (tip
  (-70297689863723)) (node 9243378682332 empty (tip 2216895453634) empty empty empty) empty (tip
  2772195079576)) empty)) empty) empty empty) empty (node 0 (node 0 empty empty empty (node 0
  empty (node (-8577626570425) (node 0 empty empty (node 0 empty empty empty empty (tip
  9455407013503)) (node 0 empty empty (tip (-4073187678864)) empty empty) (node 0 empty empty
  empty (tip 5703536868950) empty)) empty (node 8139342529800 empty (node 0 empty empty empty
  empty (tip 18077494622427)) empty (tip 7203543904953) (tip (-16556023116474))) (node
  47252827912325 empty (node 8701419828614 empty empty empty empty (tip 18077519561174)) (tip
  (-8806340109008)) empty (node (-10687886865664) empty empty (tip (-2252563618819)) empty
  empty)) (node (-66198650745162) empty empty (tip 1343674785260) (tip 10203107774590) empty))
  (node 0 (node 0 empty empty empty empty (node 0 empty (tip (-4193199811207)) empty empty
  empty)) (node 123184155925380 empty empty empty (tip 14739216785817) (tip (-1444676375446)))
  empty (node 6200526824096 empty (tip 29672026234836) (node 0 empty (tip (-27916163682156))
  empty empty empty) empty empty) (node (-4920937764622) empty (tip 33045525034192) (node 0
  empty (tip (-27916133771711)) empty empty empty) (tip 2017197076559) empty)) empty (node
  51733398805694 empty empty (node 12152054102652 empty (tip 8419512159332) empty (tip
  19010000314569) empty) (node 47678392284809 empty (tip (-4161943784923)) (node 9243380149018
  empty (tip 2216890541676) empty empty empty) empty (tip 2772193328188)) empty)) empty) (node
  119195901602116 empty empty (node 59141059302254 empty (node 4372731379528 empty empty (node 0
  empty empty empty (tip 24704171739960) empty) (tip 74003044693788) empty) empty (node
  (-102759320926896) empty (tip (-6601832896903)) (node 0 empty empty empty empty (tip
  24704179276455)) empty (tip (-6716616886361))) empty) (node (-151061749316437) empty (node 0
  empty empty empty empty (tip 91247549621899)) (tip 117139556462358) empty (tip
  (-68831396375648))) empty) empty (node 303913892075209 empty (node 122831759786599 empty empty
  (node 20147441463889 empty (node 0 empty empty empty empty (tip 36357759151252)) empty (tip
  24420361626695) (tip (-35031098264096))) (node 0 empty (node 0 empty empty empty empty (tip
  36357823544775)) (node 60968074017288 empty empty empty empty (tip 9898745827690)) empty (node
  22311543129481 empty empty (tip 22322742207684) empty empty)) (node (-56479041206238) empty
  empty (tip 2255006982386) (tip 5560289074881) empty)) (node 0 empty (node 295008803078575
  empty empty (node 0 empty empty empty empty (tip 13383559225222)) empty (tip 20144968246494))
  empty (node 0 empty (node 72894490031548 empty empty empty empty (tip (-8966149928700))) (node
  0 empty (tip (-53210143168820)) empty empty (node 13383535362998 empty (tip (-14183112451271))
  empty empty empty)) empty (node 20870129477142 empty (tip 23962252870266) empty empty empty))
  (node (-14155682518981) empty (node 192898479855108 empty empty empty (tip (-8966215007848))
  empty) (node 0 empty (tip (-53210007400150)) empty (node 0 empty (tip (-14183062580755)) empty
  empty empty) empty) empty empty)) empty (node 58049790498569 empty (node 35789798779551 empty
  empty (tip 22705379691490) empty empty) (node 0 empty (tip 40170487009596) empty empty empty)
  (node 0 empty (node 0 empty empty (tip 2331306215142) empty empty) (node 0 empty (tip
  23376149577693) empty empty empty) empty empty) empty)) empty) empty empty) empty empty empty)

theorem g24_eq : rect cols2 cols4 = g24 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g25 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 220629809138998 (node 0 empty
  empty (node (-5582451191094) empty (tip 260749069277) empty (tip 10618769372363) empty) (node
  12148848927986 empty (tip 260753048135) (tip (-4114956695294)) empty (tip 8313722943029))
  empty) empty (node (-45531771552530) (node 0 empty empty empty (tip 4824750021166) empty)
  empty empty (tip 1193266567312) empty) (node (-59531039381948) (node 0 empty empty (tip
  (-4114948871007)) empty empty) (node 1195818450903 empty empty (tip 32123368374510) empty
  empty) (node 7196414464081 empty empty empty empty (tip (-4203647069973))) empty (node
  (-51552170279555) empty empty (tip 16062887496409) empty empty)) empty) empty (node
  (-143512473628786) (node 0 empty (node (-50338243650564) empty empty (tip (-9491770937927))
  empty empty) (node 0 empty (tip (-50018483788271)) empty (tip 10437307131126) (tip
  (-525801196508))) empty (node (-7746870637440) empty (tip (-14718669220279)) (tip
  7431604760525) (tip 10437313197656) empty)) (node 123368436506101 (node 0 empty empty (node
  (-9491760266987) empty (tip (-156085830388)) empty empty (tip 5484233325004)) (node 0 empty
  (tip (-156088506296)) empty empty (tip (-208157472145))) (tip 7431622878656)) empty (node
  (-39550451655278) empty (tip 4481555422979) empty (tip 12958469694853) (node (-6580105409868)
  empty empty empty (tip 2701091052201) empty)) (node 16741947865917 empty empty (tip
  6716119845317) empty empty) (node (-8308053893474) empty empty (node (-21894214254780) empty
  empty empty (tip 2701079750552) empty) (node 0 empty empty (tip (-2252592027602)) empty empty)
  empty)) (node (-41550134913283) (node 0 empty (tip (-25967177541646)) empty (node 0 empty (tip
  (-12665126955192)) (tip 5680648028337) empty empty) (node (-525838554442) empty (tip
  (-9180703903427)) (tip 5680648819371) empty empty)) (tip (-54126506102170)) empty empty (tip
  3598571951678)) empty (node 23429603738476 empty (node 9041190132942 empty empty (node
  1529928078940 empty empty empty (tip 14980366661757) empty) (tip 36560190273504) (tip
  (-6461741876254))) (node 23047473657779 empty (node 17384656062202 empty empty empty (tip
  14980367217647) empty) empty (node 0 empty (tip 2216906374654) empty empty empty) empty) (node
  0 empty empty (tip 6716121177414) empty empty) empty)) empty) empty empty) empty (node 0 (node
  0 empty (node 0 empty empty (node 0 (node 0 empty (node 0 empty empty empty (tip
  5680624446439) empty) empty (node 0 empty (tip (-156083780836)) empty empty empty) empty)
  (node 9521370787915 empty empty empty (tip 9197380846471) empty) empty (node (-7167341821032)
  empty (tip (-1361967651167)) (node 0 empty (tip (-9634887289916)) empty empty empty) empty
  (tip 13321220417900)) empty) (node (-56823591107039) (node 0 empty (node 0 empty empty empty
  empty (tip 5680625237467)) (node 0 empty (tip (-156081104924)) empty empty empty) empty empty)
  (node 9521381384965 empty empty (tip (-3608929239657)) empty (tip 12806323786452)) (node
  (-8273587711641) empty (tip 93768004167) empty (node 0 empty (tip (-4817463989421)) empty
  empty empty) (tip 13321231686440)) empty (node 1106250479133 empty (tip (-1455735192272))
  empty (node 0 empty (tip (-4817425815449)) empty empty empty) empty)) empty) empty (node 0
  empty (node (-17776310075983) (node 0 empty empty (node 0 empty empty empty empty (tip
  5484228872484)) (node 0 empty empty empty empty (tip (-208165321085))) empty) empty (node
  (-35760986623120) empty (tip 4481550003375) empty (tip 12958439066393) (node (-6580083193788)
  empty empty empty (tip 2701076800094) empty)) empty (node 0 empty empty (node
  (-15905264489721) empty empty empty (tip 2701065498496) empty) (node 0 empty empty (tip
  (-2252588625197)) empty empty) empty)) (node 0 (node 0 empty empty empty (node 0 empty (tip
  (-12665101242787)) empty empty empty) (node 0 empty (tip (-9180686944695)) empty empty empty))
  (node (-4155257963171) empty empty (node 0 empty empty empty (tip (-4870227960629)) empty)
  (tip 11249775423441) empty) empty (node 26597612184785 empty (tip (-24064376808219)) empty
  empty (tip 3463176417338)) (node 6651105343607 empty (tip (-24530502903419)) (node 0 empty
  empty empty (tip (-4870186128908)) empty) (tip 12276936042068) empty)) empty (node 0 empty
  (node (-10516099011583) empty empty (node 7518871532359 empty empty empty (tip 14980370993347)
  empty) (tip 45552785377288) (node (-6461747636294) empty empty empty (tip (-485305982075))
  empty)) (node 11017449825013 empty (node (-17643957605751) empty empty empty (tip
  14980371549236) empty) empty (node 8837555116387 empty (tip 2216901462681) empty empty empty)
  (node 0 empty empty empty (tip (-485275054225)) empty)) (node 20051952875385 empty (tip
  (-9418848102678)) (tip 4410102201372) empty empty) empty)) empty) (node 902937188284360 empty
  empty empty (node 99275080605275 empty (node 7668486448342 empty empty (tip 19774879212338)
  (node 0 empty empty (tip (-16042775649629)) empty empty) empty) (node 111044856445543 empty
  (tip 18436252862382) empty empty (tip 13947630675439)) empty (node 31453479910137 empty (tip
  6645606471896) (tip 44901479775621) (node 0 empty empty (tip (-16042738088263)) empty empty)
  empty)) empty) empty (node 127599029226460 empty (node 1116085152024259 empty empty (node
  (-141655443266657) empty empty empty (node (-5105003835342) empty empty empty empty (tip
  9898702120803)) (node 11604900928538 empty empty empty (tip 14276304777261) empty)) (node 0
  empty (node 0 empty empty (tip 55552708576281) empty empty) (tip (-33503615730524)) empty
  empty) (node 24282722142116 empty (node 0 empty empty (tip 55552627606115) empty empty) (node
  (-59494024232909) empty empty empty (tip 14276305156465) empty) (node 27226783943552 empty
  empty (tip 22322690573745) empty empty) empty)) (node 0 empty (node (-191942486328199) empty
  empty empty empty (node 6110059893721 empty empty empty (tip (-11246467532247)) empty)) empty
  (node 0 empty (node (-124674529674806) empty empty empty empty (node 6555884211626 empty empty
  (tip 17306561557532) empty empty)) empty empty (node 0 empty (node (-67080394355363) empty
  empty (tip 17306578630230) empty empty) (node 0 empty (tip (-14183113473029)) empty empty
  empty) empty empty)) (node 0 empty (node (-40515143472007) empty empty empty (node
  (-4690550526693) empty empty (tip 17306522235059) empty empty) empty) empty (node 0 empty
  (node (-43117978596860) empty empty (tip 17306539307812) empty empty) (node 0 empty (tip
  (-14183063602456)) empty empty empty) empty empty) empty)) empty (node (-51896847044411) empty
  (node 509676463579719 empty empty (node (-42284039277149) empty empty empty (tip
  (-11700638813091)) empty) (node 0 empty empty (tip (-9369345542416)) empty empty) empty) (node
  0 empty (tip 184870342507826) empty (node 0 empty (tip 23376169554515) empty empty empty)
  empty) empty empty)) empty) empty empty) empty empty empty)

theorem g25_eq : rect cols2 cols5 = g25 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g26 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node 0 (node 0 empty (node
  11740308494208 empty empty empty (tip 15230902905055) empty) empty (node 16473116467571 empty
  (tip (-4334665199930)) empty empty empty) empty) (node 62630936493670 (node 0 empty empty
  empty (tip 15230948578356) empty) empty empty (tip 20732951765555) empty) empty (node
  (-3133263545991) (node 0 empty (tip (-4334664508309)) empty empty empty) (tip 28077110674866)
  (node 0 empty (tip (-34286389839931)) empty empty empty) empty (tip 23476817628418)) empty)
  empty empty) (node 0 empty (node 0 (node 0 empty (node 0 empty empty (tip 17918820416528) (tip
  3134265784478) empty) empty (node 0 empty (tip 260765845341) empty empty empty) empty) empty
  (node (-29306254306462) (node 0 empty (node 260744937127 empty empty empty (tip 5680631673521)
  empty) empty (node 16231291262344 empty (tip (-156090497119)) empty empty empty) empty) (node
  (-12166280456595) (node 0 empty empty empty (tip 5680655255428) empty) empty empty (tip
  12331690876064) empty) empty (node 8513983310442 (node 0 empty (tip (-156095222583)) empty
  empty empty) (tip (-840467424935)) (node 0 empty (tip (-9634891464809)) empty empty empty)
  empty (tip 20271778758121)) empty) (node 8657893649199 (node 0 empty empty empty empty (tip
  8313738143424)) empty empty empty empty) empty) empty (node 0 (node 0 empty (node 0 empty
  empty empty (tip 10437312722902) empty) empty (node 0 empty (tip (-27626174666681)) (tip
  (-12555348630981)) empty empty) empty) (node 0 (node 0 empty (node 0 empty empty empty (tip
  (-11350458188726)) (tip 6578161053162)) empty empty (node 0 empty (tip (-156082506564)) empty
  empty empty)) empty (node 1206301062830 (node 0 empty empty empty empty (tip 5484236791868))
  empty empty empty empty) (node 28860208869296 (node 0 empty empty empty empty (tip
  (-208164670828))) (node (-13265770844729) empty empty empty empty (tip 6578192867924)) (node
  160341704688 empty (tip (-156084941974)) empty empty (tip 5300395995278)) empty (node
  21856173068556 empty (tip (-156088575626)) empty empty empty)) empty) (node 51686941839902
  (node 0 empty (node (-24051336721593) empty empty (tip 5680652543673) empty empty) (node 0
  empty (tip (-14852174668821)) empty (tip (-4217137836519)) empty) (node 0 empty (tip
  (-12665081010678)) empty empty empty) (node 0 empty empty empty (tip (-208172519763)) empty))
  (node (-54778963835146) empty empty (node 0 empty empty empty (tip (-4870221689830)) empty)
  (tip 21687073157156) empty) empty (node 103897523556311 (node 0 empty (tip (-12665106723047))
  empty empty empty) (node (-80916902185637) empty empty (tip 5680654114138) empty empty) (node
  27778194701714 empty (tip (-14852184176120)) empty empty empty) empty (node 12077637510156
  empty (tip (-17238877113219)) (tip 5680654509232) empty empty)) (node 29642578427573 (node 0
  empty (tip (-9180713081256)) empty empty empty) (tip (-53947076582845)) (node 0 empty empty
  empty (tip (-4870179858165)) empty) (tip 22714242633713) empty)) empty (node 14585741508037
  (node 0 empty (tip (-14718685805304)) (node 0 empty empty empty (tip 5484232339340) empty)
  (node 0 empty (tip (-9180696122499)) empty empty empty) empty) (node 5010008121016 empty empty
  empty (tip 8992606084959) (node 0 empty empty empty (tip (-485309827245)) empty)) (node
  11017463794583 empty (tip (-9766861602092)) empty (tip 8837570347303) (node 0 empty empty
  empty (tip (-485278899332)) empty)) (node 20051997299980 empty (tip (-9418852229175)) (tip
  4410107584003) empty empty) empty)) empty) empty empty) empty (node 0 (node 0 empty (node 0
  empty empty empty (node 0 (node 0 empty (node 0 empty empty (tip 5680628961746) empty empty)
  empty empty (node 0 empty (tip (-156077781104)) empty empty empty)) (node 9521431093935 empty
  empty (tip 12806332727277) empty (tip (-3608931546058))) (node 1106263249137 empty (tip
  (-1455719345309)) empty (node 0 empty (tip (-4817436167860)) empty empty empty) empty) empty
  (node (-8273588756760) empty (tip 93782653032) (tip 13321239895752) (node 0 empty (tip
  (-4817474341839)) empty empty empty) empty)) empty) (node 0 empty (node 0 (node 0 empty empty
  (node 0 empty empty empty (tip (-4217122494673)) empty) (node 0 empty empty (tip
  (-11350466564637)) empty empty) empty) empty (node 94056180912660 empty empty empty (tip
  3741175415795) empty) (node (-6860002764759) empty (node 0 empty empty (tip (-43410835488236))
  empty empty) (tip 48825034490270) empty (tip (-10223017126943))) empty) empty (node 0 (node 0
  empty empty (node 0 empty (tip (-14852172970608)) empty empty empty) empty (node 0 empty empty
  (tip 6578156467379) empty empty)) (node (-4592079571932) empty empty (tip 9635097954886) (node
  0 empty empty (tip (-7289519207360)) empty empty) empty) (node 22460192570450 empty (tip
  (-34099495400439)) empty empty (tip 1214095116712)) empty (node 1989300323202 empty (tip
  (-24422959810479)) (tip 13510417155776) (node 0 empty empty (tip (-7289536848507)) empty
  empty) empty)) empty) (node 0 empty (node 0 empty empty (tip 1206298516557) (node
  28860216313305 empty (node (-13265750781586) empty empty empty empty (tip 6578188282139))
  (node 160343133053 empty (tip (-156080216506)) empty empty (tip 5300392566077)) empty (node
  21856162197756 empty (tip (-156083850166)) empty empty empty)) empty) (node 0 empty empty
  empty (node 29064953825190 empty (node (-29226331354261) empty empty (tip 5680630532215) empty
  empty) (node 27778114922268 empty (tip (-14852182477937)) empty empty empty) empty (node
  8614463020372 empty (tip (-17238874519873)) (tip 5680630927320) empty empty)) (tip
  8388718606873)) empty empty) empty) (node 0 empty empty (node (-235765101111520) empty (node
  (-33198820389650) empty empty empty (tip 42163432488591) empty) empty (node 4721721629135
  empty (tip (-27369982653630)) (node 0 empty (tip (-17179783119720)) empty empty empty) empty
  (tip 84905531240252)) empty) (node 78177872326340 empty (node 0 empty empty (tip
  141083769977335) empty empty) (tip (-111560354615034)) empty (tip 48872319913401)) empty)
  empty (node 0 empty (node 13462237848595 empty empty (tip (-3454458299543)) (node 0 empty
  (node 0 empty empty (tip 18832523891948) empty (tip 22707851951552)) (node 17530687517242
  empty (tip (-1361962300033)) empty (node 0 empty (tip (-9634896091281)) empty empty empty)
  (tip 31993561183959)) empty (node 14631158257242 empty (tip (-1361962374751)) (tip
  26019537287723) (node 0 empty (tip (-9634896091278)) empty empty empty) empty)) (tip
  21691628638553)) (node 0 empty (node 14612871542464 empty empty (node 0 empty (node 0 empty
  empty empty (tip (-7289525895261)) (tip (-7289543536430))) empty (node 1960772399193 empty
  empty empty empty (tip (-12952158004819))) (node 1960777528777 empty empty empty (tip
  (-12952141137519)) empty)) empty (tip 24481303724555)) empty (node 0 empty (node
  (-56736317158083) empty empty empty empty (tip 1042585197570)) (node 0 empty (tip
  (-34099479977685)) empty empty (tip 1214101386655)) empty (node 30102365251190 empty (tip
  (-55320674505847)) empty empty empty)) (node 60455531278511 empty (tip (-43670912270981))
  empty empty empty)) empty (node 17511296687247 empty empty empty (node 0 empty empty (node 0
  empty (tip (-24033791882331)) empty empty empty) empty empty) empty)) empty) empty empty)
  empty empty empty)

theorem g26_eq : rect cols2 cols6 = g26 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g27 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 0 empty empty empty (node
  27992610625837 (node 0 empty (node 521518893476 empty empty (tip 5680627231060) empty (tip
  5680626968153)) (node 10437306462376 empty (tip (-156079886781)) empty empty empty) empty
  (node 10437319458182 empty (tip (-156078999247)) empty empty empty)) (node 15848301288726
  (node 0 empty empty (tip 5680650812998) empty (tip 5680650550046)) empty (tip 45034999016373)
  empty (tip 12331686808197)) (node (-27197447913330) (node 0 empty (tip (-156084612245)) empty
  empty empty) (tip (-840442456734)) empty (node 0 empty (tip (-9634900157246)) empty empty
  empty) (tip 20271774137776)) empty (node 6168593459105 (node 0 empty (tip (-156083724707))
  empty empty empty) (tip (-840432455034)) (tip 13321229561347) (node 0 empty (tip
  (-9634900157323)) empty empty empty) empty)) empty) empty (node 0 empty (node
  (-54351207374897) empty empty (node 13757245923432 empty (node (-2908725474457) empty empty
  empty (tip (-11350475806558)) (tip 6578176869626)) empty (node 10988359748427 empty (tip
  (-156089248875)) empty empty (tip 5300389521611)) (node 20428870592213 empty (tip
  (-156081252277)) empty empty empty)) (node 18662806806594 empty empty (tip (-12555333277178))
  empty empty) (node 29994369046482 empty (node 573104436943 empty empty empty (tip
  (-11350486770956)) empty) (node 0 empty (tip (-156088517983)) empty empty empty) (node
  13796505282417 empty (tip (-156078977893)) empty empty empty) empty)) (node 0 empty (node
  (-30929823560450) empty empty (node 12706461786449 empty empty empty (tip (-4217088048712))
  empty) (node 7449030164185 empty empty (tip 5680645784582) empty empty) (node 0 empty empty
  (tip 5680648743670) empty empty)) empty empty (node 0 empty (node (-25500203071182) empty
  empty (tip 5680648925935) empty empty) (node 16509468764183 empty (tip (-14852175704393))
  empty (tip (-4217172449526)) empty) (node 16523878116320 empty (tip (-17238890466761)) (tip
  5680650387041) empty empty) empty)) empty (node 0 empty (node (-42186458167851) empty empty
  empty (tip 10437298360460) empty) (node 26221731781261 empty (tip (-29416598461253)) empty
  (tip 10437308595827) empty) (node 30170067239275 empty (tip (-27626178215977)) (tip
  (-12555379880370)) empty empty) empty)) empty) empty empty) empty (node 0 (node 0 empty empty
  empty (node 0 empty (node 0 empty empty (node 0 empty (node (-2908711327712) empty empty empty
  (tip (-11350484182458)) (tip 6578172283840)) empty (node 551058059856 empty (tip
  (-156084523414)) empty empty (tip 5300386092422)) (node 20428861861274 empty (tip
  (-156076526824)) empty empty empty)) empty (node 29994352541055 empty (node 573114144274 empty
  empty empty (tip (-11350495146899)) empty) (node 0 empty (tip (-156083792517)) empty empty
  empty) (node 3359192678841 empty (tip (-156074252435)) empty empty empty) empty)) (node 0
  empty (node (-30929790873213) empty empty (node 12706393598254 empty empty empty (tip
  (-4217072706958)) empty) (node 7449029803122 empty empty (tip 5680622202697) empty empty)
  (node 0 empty empty (tip 5680625161765) empty empty)) empty empty (node 0 empty (node
  (-25500181209318) empty empty (tip 5680625344003) empty empty) (node 16509398221672 empty (tip
  (-14852174006196)) empty (tip (-4217157107603)) empty) (node 16523861458332 empty (tip
  (-17238887873394)) (tip 5680626805121) empty empty) empty)) empty empty) empty) (node 0 empty
  empty empty (node 55733075193695 empty (node 51242243146500 empty empty (tip 190674874495455)
  empty (tip 49294697577124)) (node (-149354933930280) empty (tip 17801617903099) empty (node 0
  empty (tip (-30711496734265)) empty empty empty) (tip 82399807797095)) empty (node
  1986693115125 empty (tip 16562353101321) (tip 23045482464136) (node 0 empty (tip
  (-30711502654011)) empty empty empty) empty)) empty) empty (node 0 empty (node 26974470869789
  empty empty (node 41349684358292 empty (node 0 empty empty empty (tip 89868225794799) (tip
  22707817968215)) empty (node (-40882376700246) empty (tip (-1361955293241)) (node 0 empty (tip
  (-9634889169430)) empty empty empty) empty (tip 31993529534471)) (node 29806978305291 empty
  (tip (-2723907261270)) (node 0 empty (tip (-9634889169365)) empty empty empty) (tip
  13321227607453) empty)) (node 0 empty empty (tip 7209568198730) empty (tip 15696615159487))
  (node 65979723935568 empty (node 0 empty empty (tip 18832495000171) (tip 89868230055320)
  empty) (node 24275270122133 empty (tip (-1361943315947)) empty (tip 13321229226033) (node 0
  empty (tip (-9634906882329)) empty empty empty)) (node (-39480093414683) empty empty (tip
  26019508327150) empty (node 0 empty (tip (-9634906882322)) empty empty empty)) empty)) (node 0
  empty (node (-43352750949579) empty empty (node 0 empty empty empty (tip 3741143693659) (tip
  4955221161365)) (node 0 empty (node 0 empty empty (tip (-43410860308650)) empty (tip
  (-7289535465951))) (node 0 empty empty empty empty (tip (-12952158312515))) empty (tip
  (-8754928146543))) (node 3594412878895 empty (node 0 empty empty (tip (-43410860308733)) (tip
  (-7289517824798)) empty) (node 0 empty empty empty (tip (-12952141445178)) empty) (tip
  (-9797509930391)) empty)) empty empty (node 14159990037023 empty (tip (-46143300071678)) (node
  0 empty (tip (-34099488807729)) empty empty empty) (node 0 empty (tip (-55320703359963)) empty
  empty empty) empty)) empty (node 40517109491537 empty (tip (-22461262325721)) (node 0 empty
  (tip (-36145708574177)) empty (node 0 empty (tip (-24033807775570)) empty empty empty) empty)
  empty empty)) empty) empty empty) empty empty empty)

theorem g27_eq : rect cols2 cols7 = g27 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g33 : Table :=
  (node 2361740052339539 empty (node (-170598807992854) (node 0 empty (node 1259750573877576
  empty empty (tip (-290192445720236)) empty empty) (node (-924496823778922) (node 0 empty (tip
  150571329067310) (node 0 empty (tip 49415297920510) empty (tip (-41798473457636)) empty) (tip
  (-130032670062032)) empty) (node 1604104324643352 empty empty (tip (-2504613679240)) (tip
  (-89881559700560)) empty) empty (node (-1001209534812832) empty (tip 148712578474334) (tip
  3650381874284) empty (tip (-29271569800934))) empty) empty empty) empty (node
  (-973932240125318) (node 0 empty (node 0 empty empty (tip (-2504611569592)) (tip
  (-86231176759044)) empty) (node 0 empty (tip 117874223787390) empty (tip (-114752423373106))
  empty) (node 0 empty (tip 148712549731632) empty empty (tip (-29271573104964))) empty) (node
  2277135986483146 empty empty (tip (-227695218060556)) (tip (-106159463038946)) empty) empty
  (node (-1017789837633782) empty (tip 457945400467140) empty empty (tip (-87405873673080)))
  empty) empty empty) empty empty empty)

theorem g33_eq : rect cols3 cols3 = g33 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g34 : Table :=
  (node 0 empty (node 92733222321768 (node 0 empty (node 0 empty empty (node 8923366349241 (node
  0 empty (node 0 empty empty empty (tip (-1303668125058)) empty) empty (tip (-12609589471894))
  empty) (node (-10996771370808) (node 0 empty empty empty (tip (-1303677602253)) empty) empty
  empty (tip (-21240742056115)) empty) empty (node (-34627526754488) empty (tip
  (-2935813949316)) (tip (-2788014968379)) empty (tip (-12301911730198))) empty) empty empty)
  (node 0 empty (node 0 empty empty (tip 4418334322090) empty empty) empty (node 196061996526224
  (node 0 empty (node 310129453276760 empty empty empty empty (tip (-50093024280133))) (node 0
  empty (tip 128148302005801) empty empty (tip (-105046854048505))) empty (node
  (-233191773496267) empty (tip 72602062639899) empty empty empty)) (node 884191783850416 (node
  0 empty empty empty empty (tip (-50093004328173))) empty (node 13305354147174 empty empty
  empty empty (tip (-31174206181468))) (tip 136326392104209) (tip (-344646966346225))) (node
  71383687574738 (node 0 empty (node 128148325574445 empty empty empty empty (tip
  (-12273592254690))) empty (node 0 empty (tip 25330210019264) empty empty (tip
  (-27635948744210))) (node (-105046868596688) empty (tip 19517048098723) empty empty empty))
  (node 503455267869306 (node 0 empty empty empty empty (tip (-12273588782984))) empty (tip
  16282433745094) (node 3966210496484 empty empty empty empty (tip (-6704949935183))) (tip
  (-70777978912275))) empty (node 2567369786977 (node 0 empty (tip 12665101229430) empty empty
  (tip (-13817977834237))) (tip 57183759592067) empty empty (tip (-70811064764565))) (node
  (-440678061753125) (node 0 empty (tip 19517035911348) empty empty empty) (tip 86876629681304)
  (tip (-39521040468346)) (node (-8251981004938) empty (tip 10788397354667) empty empty empty)
  empty)) empty (node (-672473798480416) (node 0 empty (tip 72602008395050) empty (node 0 empty
  (tip 19517023935745) (tip (-12273587216085)) empty empty) empty) (node 623252538161472 empty
  empty (tip (-48334856546066)) empty (tip 31609171288753)) (node (-108004828141867) empty (tip
  125665206603652) empty (tip 3793522052672) empty) (node (-106647145755746) empty (tip
  61611063378593) (tip (-36479296836613)) empty empty) empty)) empty) empty empty) empty (node
  321402682986386 (node 0 empty (node 0 empty empty (tip 4418316584488) (tip 29509907138583)
  empty) empty (node 0 empty empty (node 0 (node 0 empty (node 0 empty empty empty empty (tip
  (-12273590687795))) empty (node 0 empty (tip 12665108789821) empty empty (tip
  (-13817970909958))) (node 0 empty (tip 19517036123118) empty empty empty)) (node
  164953665101838 empty empty (tip 16282424129797) (node 3966211570972 empty empty empty empty
  (tip (-6704948503986))) (tip (-70777991229858))) empty (node 2567374175323 empty (tip
  57183758343785) empty empty (tip (-70811065292416))) (node (-166497023356299) empty (tip
  86876599449161) (tip (-39521027538780)) (node (-8251991594200) empty (tip 10788381016234)
  empty empty empty) empty)) empty (node 15804040517327 empty (node 156558369609689 empty empty
  (tip (-48334878314345)) empty (tip 31609195531052)) (node (-107682616565548) empty (tip
  74214192448080) empty (tip 3793528691224) empty) (node 5684290040928 empty (tip
  61611102092900) (tip (-36479317184438)) empty empty) empty)) empty) (node 232382362294654
  empty empty (node 77477558906620 empty empty empty (tip 8786892702936) empty) (node
  220343058336820 empty (node 102261329716 empty empty (tip 29185461186147) empty (tip
  (-98382739333133))) (node 121968881923569 empty (tip (-3682933985142)) empty empty (tip
  (-45572512328903))) empty (node (-218140876402000) empty (node (-9537586931782) empty empty
  (tip 21002326477123) empty empty) (tip 112769753521280) (tip (-24880321421614)) empty)) empty)
  empty (node 290243461071948 empty (node 575509767021603 empty empty (node 49075261773116 empty
  empty empty (node 3572603139532 empty empty empty empty (tip 5498004470540)) (tip
  (-67014450755074))) (node 0 empty empty (tip 27636392895802) empty (tip (-11371031058360)))
  (node (-443579416049246) empty empty (tip 22575821693170) empty empty)) (node 0 empty (node
  395966345314908 empty empty empty (node 0 empty empty empty empty (tip (-13249381447205)))
  (tip (-163507832818195))) empty (node 0 empty (tip 76673472048054) empty empty (tip
  (-81291952888719))) (node (-377666579120610) empty (tip 240719735853254) empty (node 0 empty
  (tip 44499151775395) empty empty empty) empty)) empty (node (-274822298581543) empty (node
  590777315608551 empty empty (tip (-107194062860905)) (node 0 empty empty (tip
  (-27232794922875)) empty empty) empty) (node 0 empty (tip 267612210627945) empty (node 0 empty
  (tip 47979131846973) empty empty empty) empty) empty empty)) empty) empty empty) empty empty
  empty)

theorem g34_eq : rect cols3 cols4 = g34 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g35 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 553931976464256 (node 0 empty
  empty (node 817568739163 empty (tip 4069734908609) empty (tip 14132328199107) empty) (node
  (-37656324597410) empty (tip 4069727921335) (tip 821815324242) empty (tip 20142595052223))
  empty) empty (node 2519643972040 empty (tip 9675631159455) empty (tip (-32294100537217))
  empty) (node (-13424295433980) (node 0 empty empty (tip 821812835475) empty (tip
  917379958176)) empty (tip 9848098492833) empty (tip (-25558039915866))) empty) empty (node
  (-322066507823645) (node 0 empty (node 12401762019545 empty empty (tip 8469655305074) (tip
  6957032380615) (tip (-34868522900309))) (node 0 empty empty empty (tip 6957030615901) (tip
  (-12546107122656))) empty (node (-26413307015937) empty (tip 9377034243486) (tip
  (-9691064105968)) empty empty)) (node 573133755434428 (node 0 empty empty (tip 8469636254862)
  (node 0 empty (tip 147167060797) (tip 4073181706983) empty empty) (node (-18134757346082)
  empty (tip 147166860263) (tip 8310141499225) empty empty)) empty (node (-27955849468445) empty
  empty empty empty (tip (-36105860387024))) (tip 40761384311331) (tip (-170003527785810)))
  (node (-71916297951688) empty (node 290858871365142 empty empty (tip 9527413999879) (node
  (-839788275132) empty empty empty empty (tip (-12788787312838))) (tip (-108440885861986)))
  empty (node 15134736072348 empty (node 50681041402047 empty empty empty empty (tip
  (-19493751975844))) empty empty (node (-33337309670967) empty (tip 20634501860378) empty empty
  empty)) (node (-245290646533957) empty (tip 134945186703260) (tip (-2563188183737)) (node
  (-951723630690) empty (tip 9846097970202) empty empty empty) empty)) empty (node
  (-370145812942537) (node 0 empty (node 9377048121692 empty empty (tip (-7677200106807)) empty
  (tip 1192083703677)) empty (node 0 empty empty (tip (-4638671747487)) empty (tip
  1192081971145)) empty) (tip 157336828767855) (node (-21677567087729) empty (tip
  47790458795774) empty empty empty) (tip (-25591861386490)) empty)) empty) empty empty) empty
  (node 295387844319792 (node 0 empty (node 0 empty empty (node (-12613703221916) (node 0 empty
  empty empty (node 0 empty (tip 147164348587) empty empty (tip 1192086433172)) empty) (node
  16498527029683 empty empty (tip (-3396059402927)) (tip 10972289302137) empty) empty (node
  (-4996749892163) empty (tip 10054962422658) empty empty (tip 8103666826697)) empty) (node
  8025360588768 (node 0 empty empty empty empty (node 0 empty (tip 147164148063) (tip
  1192088165698) empty empty)) (node 16498511118637 empty empty (tip 10972284336787) (tip
  (-3396058477135)) empty) (node 7388731990895 empty (tip 6760489974662) empty empty (tip
  (-995733496674))) empty (node (-12385477168640) empty (tip 3294459909574) (tip 9099388414461)
  empty empty)) empty) empty (node 0 empty (node 140221149483879 (node 0 empty empty empty (node
  0 empty empty (tip 4073180408730) empty empty) (node 0 empty empty (tip 8310146882466) empty
  empty)) empty empty empty empty) (node 0 (node 0 empty (node 0 empty empty empty empty (tip
  (-4638671832784))) empty empty empty) (node 110941855878068 empty empty (tip 9527407495870)
  (node 7727704042969 empty empty empty empty (tip (-12788782337622))) (tip (-50687706889625)))
  empty (node 17348732727013 empty (node 50681003986491 empty empty empty empty (tip
  (-19493745569443))) (tip 9206750471705) empty (node (-45214090760608) empty (tip
  20634489803031) empty empty empty)) (node (-82842909393614) empty (tip 40044449922956) (tip
  (-2563192786492)) (node 7366645816997 empty (tip 9846102251271) empty empty empty) empty))
  empty (node (-73150644354128) (node 0 empty (node 0 empty empty (tip (-7677204422401)) empty
  empty) empty empty empty) (node 15281682563690 empty empty (tip (-30289606498248)) (tip
  13201232840873) empty) (node (-50451106719662) empty (tip 2694744077322) empty (tip
  16184121171313) empty) (node 27235243854068 empty empty (tip (-31408351147453)) empty (tip
  16205838167470)) empty)) empty) (node 1088616278206445 empty empty (node 263297354662573 empty
  empty empty (node 35921210441885 empty empty empty empty (tip 19238311760533)) empty) (node
  (-254298409089032) empty (node 7213139749613 empty empty (node 125968870119259 empty empty
  empty empty (tip (-21412163674489))) empty (node (-20803586302815) empty empty (tip
  21002348281657) empty empty)) (node 280897245048223 empty (node 3507210780108 empty empty
  empty empty (tip (-21412159480883))) empty (tip 17954724348393) (tip (-89975662568083))) empty
  (node 12564366091323 empty (tip 267591394932) (tip 44555372141675) empty empty)) empty) empty
  (node (-487492586145806) empty (node 1734133001153353 empty empty (node (-6255210137620) empty
  empty empty empty (tip (-85288833734971))) (node 0 empty empty (node 536983950147 empty empty
  empty empty (tip 5498012210154)) empty (node 16079138395635 empty empty (tip 2383763513730)
  empty empty)) (node (-494329478715556) empty empty (tip (-1976395126344)) (node 4664546855258
  empty empty (tip 2383762138054) empty empty) empty)) (node 0 empty (node 711056656762618 empty
  empty empty (node 0 empty empty empty empty (tip (-37940549596788))) (tip (-402735840398109)))
  empty (node 0 empty (node 166459504510468 empty empty empty empty (tip (-51189986971243)))
  empty empty (node (-98429349712636) empty (tip 85393382159079) empty empty empty)) (node
  (-482089633302120) empty (tip 513392649147763) empty (node 0 empty (tip 40894226440581) empty
  empty empty) empty)) empty (node (-786172026221974) empty (node 665342951499375 empty empty
  (tip (-138397430210797)) (node 0 empty empty (tip (-42927182309120)) empty empty) empty) (node
  0 empty (tip 254102558668807) empty (node 0 empty (tip 53400926765226) empty empty empty)
  empty) (node 0 empty (node 0 empty empty (tip (-70160039208566)) empty empty) (node 0 empty
  (tip 101380058363175) empty empty empty) empty empty) empty)) empty) empty empty) empty empty
  empty)

theorem g35_eq : rect cols3 cols5 = g35 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g36 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node 1459244500608 (node 0 empty (tip
  28515810889423) empty (node 5765179932573 empty (tip 4982012506179) empty empty (tip
  5363758123413)) empty) (node 80678795683616 empty empty (tip 5717402471984) (tip
  3679742155847) empty) empty (node (-13803432158291) (node 0 empty (tip 4982011491867) empty
  empty (tip 5363760378639)) (tip 59453261839243) empty empty (tip (-3506843740679))) empty)
  empty empty) (node 0 empty (node 0 (node 0 empty (node 0 empty empty empty (tip
  73290208312948) empty) empty (node 0 empty (tip 4069759554615) empty empty empty) empty) empty
  (node (-4314816536600) (node 0 empty empty empty (tip 14132355856336) empty) empty empty empty
  empty) (node (-166141916015663) (node 0 empty (tip 4069724583789) (tip 6957031618268) empty
  (node 19225189683623 empty (tip 147162763010) (tip 1192089485275) empty empty)) (node
  (-8918889861919) empty empty (tip 10972284284065) (tip (-3396062377880)) (tip 17229504992344))
  (node (-2122787336000) empty (tip 10830219567647) empty empty (tip 30923018539455)) empty
  (node 16168794126141 (node 0 empty (tip 147165475215) (tip 1192085023253) empty empty) (tip
  7364212907027) (tip 9099392644976) empty empty)) empty) empty (node 0 (node 0 empty empty
  empty (node 0 empty (tip (-54885436430806)) empty empty (tip (-10604322277353))) (node 0 empty
  empty empty (tip 6957033834994) empty)) (node 162373262022150 (node 0 empty (node 0 empty
  empty (tip 9007103149519) empty (tip 16616636462731)) (node 0 empty (tip 147172120441) empty
  empty empty) empty (tip (-26424780088041))) empty (node 14087150717191 empty empty empty (tip
  6957040502003) (tip (-25314452682209))) (node 29953151910935 (node 0 empty empty (tip
  4073188699150) empty empty) empty empty empty (tip (-10604306217698))) (node (-66102753035698)
  (node 0 empty empty (tip 8310129598411) empty empty) (node (-7580758553389) empty empty (tip
  9007109629640) empty empty) (node 11713571623109 empty (tip 147171154894) empty empty empty)
  (node 1172782670793 empty (tip 147162863038) (tip 13327993673555) empty empty) empty)) (node
  27528578329491 (node 0 empty (node 0 empty empty empty (tip 4073187400892) (tip
  (-4638677725799))) empty empty (tip (-12546131820683))) (node 15108757914067 (node 0 empty
  empty empty empty (tip (-4638677640499))) empty empty (tip 8567518441796) (tip
  (-9526981041860))) empty (node 17348779652186 empty empty (tip 9206767106017) empty (tip
  (-11876807469332))) (node (-17710526517153) empty (tip 4340801981934) empty (tip
  8318392317493) empty)) empty (node 10124058028993 (node 0 empty (node 0 empty empty (tip
  (-7677189152007)) (tip 8310134981664) empty) (node 0 empty empty empty empty (tip
  1192084017896)) empty (node 0 empty (tip (-10984803933275)) (tip (-7508312724302)) empty
  empty)) (node 61929375441792 (node 0 empty empty (tip (-7677184836408)) empty empty) empty
  (node (-41532687489509) empty empty empty empty (tip 1192084678455)) (node 19378504819184
  empty empty (tip (-12258769599473)) empty (tip 1192085001750)) (node 9920481075798 empty empty
  (tip (-7508315097801)) empty empty)) (node (-50451035317850) empty (tip 2694735580320) empty
  (tip 16184091990504) empty) (node 33963273384296 empty empty (tip (-31408313975081)) empty
  (tip 16205815825688)) empty)) empty) empty empty) empty (node 0 (node 0 empty (node 0 empty
  empty empty (node (-12613687269741) (node 0 empty empty (node 0 empty (tip 147169408235) empty
  empty (tip 1192088479921)) empty empty) (node 16498582246755 empty empty empty (tip
  (-3396051271720)) (tip 10972291019111)) (node (-12385474437667) empty (tip 3294482182986)
  empty empty (tip 9099394115489)) empty (node 7388730187168 empty (tip 6760520500241) (tip
  (-995730143888)) empty empty)) empty) (node 0 empty empty empty (node 5448562881089 (node 0
  empty (node 0 empty empty (tip 9007117453354) empty (tip (-7508311807983))) empty empty (node
  0 empty (tip (-10984809277754)) (tip 16616628409480) empty empty)) (node (-107600637431817)
  empty empty (tip 63097779016179) empty (tip (-23518488050490))) (node 141214257571178 empty
  (tip (-60229344388963)) empty (tip 42140469054803) (tip (-12087462760613))) empty (node
  (-17615830601143) empty (tip (-41720516032346)) (tip 65793027260430) empty empty)) empty)
  (node 0 empty (node 0 empty empty empty (tip (-6780490724393)) (node (-54545674598493) empty
  (node (-7580759098590) empty empty (tip 9007123933467) empty empty) (node 11713588687241 empty
  (tip 147168442692) empty empty empty) (node (-5784254796273) empty (tip 147160150821) (tip
  13328001976633) empty empty) empty)) empty empty (node 0 empty (node 46647706441085 empty
  empty (node (-11243103140444) empty empty empty empty (tip 1192089140477)) (node 6177301853528
  empty empty (tip (-12258765554670)) empty (tip 1192089463780)) (node 9920491310656 empty empty
  (tip (-7508314181469)) empty empty)) empty (tip 6728086186495) empty)) empty) (node
  43879054286253 empty empty (node (-3329466488112) empty (tip (-3809363928069)) empty (node
  (-72864024965446) empty (node (-7612665435888) empty empty (tip (-3396066641764)) empty (tip
  18115752328005)) (node (-26537328522293) empty empty empty empty (tip 12142763869531)) empty
  (node 20012374153797 empty empty (tip (-3396053128175)) empty empty)) empty) (node
  (-361784142665277) empty (node (-13558473614196) empty empty (tip 43399576706087) empty (tip
  18530321804858)) (node 27209828917026 empty (tip 9330394295948) empty empty (tip
  37727839664167)) empty (node (-22538374689823) empty (tip 1817989398930) (tip 33662354610291)
  empty empty)) empty) empty (node 58915724843823 empty (node 367301020476773 empty empty (node
  (-147230759146231) empty (node 0 empty empty empty (tip 10972303173556) (tip 13193196574268))
  empty (node (-1504049531546) empty (tip 6760488412395) empty empty (tip 26965929465238)) (node
  (-56657446245997) empty (tip 10054978566322) empty (tip 9099415725514) empty)) (node 0 empty
  empty (tip 14933684143720) empty (tip (-26415361287305))) (node (-175426266897696) empty (node
  0 empty empty (tip 3077821791182) (tip 10972285252488) empty) (node 7998991603002 empty (tip
  3294477010480) empty (tip 9099387850430) empty) (node 2644914491453 empty empty (tip
  15901369614783) empty empty) empty)) (node 0 empty (node 163591421920361 empty empty (node 0
  empty empty empty empty (tip (-12087430233140))) (node 0 empty empty empty empty (tip
  (-23898415144461))) (tip (-10552921861275))) empty empty (node (-7436143986141) empty (node
  7175007400152 empty empty empty (tip (-24251821754653)) empty) empty (node 0 empty (tip
  3720904436282) empty empty empty) empty)) empty (node 50215601568101 empty (node
  170268766825642 empty empty (tip (-26543609294869)) (node 0 empty empty (tip
  (-30861662058970)) empty empty) empty) (node 0 empty (tip 15622592878666) empty (node 0 empty
  (tip 4606958054576) empty empty empty) empty) empty empty)) empty) empty empty) empty empty
  empty)

theorem g36_eq : rect cols3 cols6 = g36 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g37 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 0 empty empty (node
  (-12613679800366) (node 0 empty (tip 4069740191077) empty (node 6957025041938 empty (tip
  147162770572) empty empty (tip 1192086485757)) empty) (node 34688563694966 empty empty (tip
  (-3396058567790)) (tip 84262554074704) empty) empty (node (-41204355405501) (node 0 empty (tip
  147165482795) empty empty (tip 1192082023729)) (tip 18194490124184) empty empty (tip
  40022426024736)) empty) (node 24887012985453 (node 0 empty (tip 4069754272147) (node 0 empty
  (tip 147170986250) empty empty (tip 1192088427336)) empty (tip 6957039408957)) (node
  19832449064914 empty empty empty (tip (-3396052106857)) (tip 67032983340775)) (node
  (-12385481764667) (node 0 empty (tip 147173698443) empty empty (tip 1192083965312)) (tip
  7364203347328) empty empty (tip 9099385123870)) empty (node (-15262648134319) empty (tip
  10830245224221) (tip (-995732058008)) empty empty)) empty) empty (node 0 empty (node 0 empty
  empty (node 10687411929512 empty (node 804674588238 empty empty empty empty (tip
  16616624754238)) empty (node 0 empty (tip 147166986413) empty empty empty) (node
  (-9628519981676) empty (tip 147163160179) empty empty empty)) (node 0 empty (node
  2753153893280 empty empty (tip 9007102373793) empty (tip 16616659312790)) (node 8474408094653
  empty (tip 147177389638) empty empty empty) empty (node (-18712611572126) empty (tip
  147171735842) (tip 13327997287612) empty empty)) empty) (node 0 empty (node 54763976017627
  empty empty empty (tip 6957030129383) (tip (-25314484676782))) empty (node 13272349425880
  empty (tip (-54885558169331)) empty empty (tip (-10604300818833))) (node (-8622219393700)
  empty empty empty (tip 6957032967924) empty)) empty (node (-9088213964712) empty (node
  23823976518747 empty empty empty (tip 6957039480357) empty) (node (-9147142929573) empty (node
  8241707353632 empty empty empty empty (tip 1192085557383)) empty (node 6957029085404 empty
  empty empty empty (tip 1192080989265)) (node 4903627131450 empty (tip (-10984752705888)) empty
  empty empty)) (node 28017109998297 empty (node (-37398532910466) empty empty (tip
  (-12258784984404)) empty (tip 1192082545847)) (node (-9468064753626) empty empty empty empty
  (tip 1192084049195)) empty (node 1643719010386 empty (tip (-10984845524179)) (tip
  (-7508308611928)) empty empty)) empty)) empty) empty empty) empty (node 0 (node 0 empty empty
  empty (node 0 empty (node 0 empty empty (node 10687423887741 empty (node 804682681107 empty
  empty empty empty (tip 16616616701094)) empty (node 0 empty (tip 147164274204) empty empty
  empty) (node (-9628523533455) empty (tip 147160447971) empty empty empty)) (node 0 empty (node
  2753145122302 empty empty (tip 9007116677630) empty (tip 16616651259500)) (node 8474419324431
  empty (tip 147174677447) empty empty empty) empty (node (-18712603544591) empty (tip
  147169023644) (tip 13328005590678) empty empty)) empty) empty empty (node 0 empty empty (node
  (-9147143530739) empty (node 8241706150383 empty empty empty empty (tip 1192090019405)) empty
  (node 0 empty empty empty empty (tip 1192085451293)) (node 4903635269395 empty (tip
  (-10984758050430)) empty empty empty)) (node 0 empty (node 17486792629368 empty empty (tip
  (-12258780939587)) empty (tip 1192087007870)) (node (-9468062004390) empty empty empty empty
  (tip 1192088511214)) empty (node 1643732460727 empty (tip (-10984850868637)) (tip
  (-7508307695607)) empty empty)) empty)) empty) (node 0 empty empty (node (-43063714998834)
  empty (node 63509269338975 empty empty (node (-7001594774485) empty empty empty (tip
  42140500573389) empty) (node 151752436149486 empty empty (tip (-6792096211798)) empty (tip
  18115751006801)) empty) empty (node (-106708566119001) empty (node 76522761202537 empty empty
  (tip (-3396061187324)) empty empty) (node (-9586407432597) empty empty empty empty (tip
  29997701000396)) empty (node 53986402572132 empty empty (tip (-3396059982240)) empty empty))
  empty) (node 11798270180341 empty (node 23894844911569 empty empty empty empty (tip
  156017425486116)) (node (-56735334718476) empty (tip 12929154008114) empty empty (tip
  15829996352754)) empty (node (-23464814811213) empty (tip 27933703062525) (tip
  (-3628408048482)) empty empty)) empty) empty (node 74127472108063 empty (node 56976705039424
  empty empty (node (-4749174569722) empty (node 0 empty empty empty empty (tip 63572079630626))
  empty (node (-12385489066350) empty (tip 3294464338565) empty empty (tip 9099396808728)) (node
  (-9580980085465) empty (tip 10054950501061) empty (tip (-995733362786)) empty)) (node 0 empty
  (node 0 empty empty (tip 74070106961588) empty (tip 76765372608498)) (node (-59109834892515)
  empty (tip 10054994457253) empty empty (tip 36065296374468)) empty (node (-36720864890455)
  empty (tip 10055004220941) (tip 25000757441039) empty empty)) (node (-13142239130807) empty
  (node 0 empty empty (tip 70992248718223) empty empty) (node (-17016818920138) empty (tip
  6760481381204) empty (tip (-995728700192)) empty) (node (-12385459326533) empty empty (tip
  9099404349042) empty empty) empty)) (node 0 empty (node 140472745511183 empty empty empty
  empty (tip (-78762595538146))) empty (node 0 empty (node (-55931383126913) empty empty empty
  empty (tip (-47416905139095))) (node 0 empty (tip (-60229449321836)) empty empty (tip
  (-12087437190171))) empty (node (-23682065506655) empty (tip (-41720569357372)) empty empty
  empty)) (node (-8773113910500) empty (node (-33870018727306) empty empty empty (tip
  733332178954) empty) (node 0 empty (tip (-60229305752410)) empty empty empty) (node 0 empty
  (tip (-45441446265281)) empty empty empty) empty)) empty (node 18388090083331 empty (node
  71799693894407 empty empty (tip (-334847196792)) empty empty) (node 0 empty (tip
  25717348876127) empty empty empty) (node 0 empty (node 0 empty empty (tip (-30861671535218))
  empty empty) (node 0 empty (tip 4606956759820) empty empty empty) empty empty) empty)) empty)
  empty empty) empty empty empty)

theorem g37_eq : rect cols3 cols7 = g37 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g44 : Table :=
  (node 1771090899499230 empty (node (-52767820580784) (node 0 empty (node 696601309906744 (node
  0 empty empty (tip (-93352765181120)) empty empty) empty (node (-280327640816074) empty empty
  empty (node (-67135786342676) empty (tip (-30482801187608)) empty empty empty) empty) empty
  empty) (node (-542434689805164) (node 0 empty (node 290945661261776 empty empty empty (tip
  (-43388833594402)) empty) (node 0 empty (tip 118233420268776) empty empty empty) (node
  (-125071222646854) empty empty (tip (-43388838022986)) empty empty) empty) (node
  1080024436922896 (node 0 empty empty empty (tip (-43388820400282)) empty) empty (node
  11031861964928 empty empty empty (tip (-28974140324814)) empty) (tip (-55266489268638)) empty)
  empty (node (-537260565684254) empty (node 145883215945094 empty empty (tip 142544795045788)
  empty empty) (node (-80373202592996) empty empty empty empty (node 0 empty empty empty (tip
  (-20478430479672)) empty)) empty (node (-20598657673426) empty (node 0 empty empty empty (tip
  48825822142204) empty) (tip (-41238579805420)) empty empty)) empty) empty empty) empty (node
  (-224478529556738) (node 0 empty (node 0 empty empty (node 11031853987136 empty empty empty
  (tip (-28974154371418)) empty) (tip (-135639708548338)) empty) (node 0 empty (tip
  241976879751810) empty (node (-80853165633056) empty (tip 51794654736762) empty empty empty)
  empty) (node 0 empty empty (node 0 empty empty empty empty (node 0 empty empty empty (tip
  (-20478427896284)) empty)) empty (node 0 empty (node 0 empty empty empty (tip 48825859558868)
  empty) empty empty empty)) empty) (node 848326903691936 empty empty (node 30070712788100 empty
  empty empty (tip (-49991021929076)) empty) (node (-163278564914994) empty empty (tip
  8394187880700) empty (node 0 empty (tip (-22910968533636)) empty empty empty)) empty) empty
  (node (-45036267930484) empty (node 122215494676436 empty empty empty (node 0 empty empty
  empty empty (tip (-31591835675672))) (node (-46467327774136) empty empty (tip 130809040142820)
  (node 8409368638192 empty empty (tip 48655709107992) empty empty) empty)) empty empty empty)
  empty) empty empty) empty empty empty)

theorem g44_eq : rect cols4 cols4 = g44 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g45 : Table :=
  (node 0 empty (node 161612153180255 (node 0 empty (node 459482272546620 empty empty (node
  (-163150518807218) (node 0 empty (tip 14707649356449) empty (node 3899356357800 empty (tip
  7006251611934) (tip (-7135425210132)) empty empty) empty) empty empty (tip (-50117769382420))
  empty) empty empty) (node (-348066554247890) empty (node 1490319353962217 (node 0 empty empty
  (tip (-18959802894246)) (node (-47177434973410) empty (tip 22836127070892) (tip 1346660170236)
  empty (tip 142392855520)) empty) empty (node (-63263387339698) empty empty empty (tip
  4293585813206) empty) (node (-82679509822423) (node 0 empty empty (tip (-17397461586561))
  empty (tip 142367267646)) (tip 21589324358447) (tip (-39352000170050)) empty (node
  (-27369685991095) empty empty (tip (-12173213287094)) empty empty)) empty) empty (node
  (-745816691998983) (node 0 empty (node 6675748895041 empty empty (tip (-42616044020500)) (tip
  7928001062159) (tip (-6896397941544))) empty empty (node (-22966858056663) empty (tip
  5706783965803) (tip (-17676956105730)) (tip 7927996418903) empty)) (node 606395683361041 (node
  0 empty empty (node (-19758980180271) empty (tip 8485031725341) empty (tip 4837038) empty)
  empty (node (-12417568739933) empty (tip 8485037903665) empty (tip 204365981482) empty)) empty
  (tip (-41963348663064)) (tip 31804484574851) (node (-21003338250387) empty empty (tip
  (-9237868736218)) empty empty)) (node 659060281049 empty (tip 13817350704891) empty empty (tip
  261401023430)) empty (node (-187510839461255) (node 0 empty (node 5706758251756 empty empty
  empty (tip (-6482899689558)) (tip 583608158313)) (node 0 empty empty empty (tip
  (-2580823138763)) (tip 583605451533)) empty empty) (node (-709155226238) empty empty (tip
  (-1005291925964)) empty empty) (tip 7094547049864) (tip 19196725101829) empty)) empty) empty
  empty) empty (node 5110461024580 (node 0 empty (node 0 empty empty (node (-63263405424757)
  empty (node 0 empty empty empty (tip 7675454492246) empty) empty empty empty) (node
  (-1584743995735) (node 0 empty empty (node 0 empty (tip 8485033676134) empty empty (tip
  583596952766)) empty (node 0 empty (tip 8485039854458) (tip 583599659558) empty empty)) (node
  0 empty empty empty empty (tip 7675447814498)) (node (-20013615060578) empty (tip
  9375988574023) empty (tip (-10309014943994)) (node 6171537930917 empty (tip 4238071906096)
  empty empty empty)) empty (node (-1889739296398) empty (tip 9376001212993) (node 6171540657293
  empty (tip 4238078575926) empty empty empty) (tip (-10309025641962)) empty)) empty) (node 0
  empty (node 0 empty empty empty (tip (-14487075773645)) empty) empty (node (-59951202987710)
  empty (tip 20355170606829) empty empty empty) empty) (node 0 empty (node 439511881465586 (node
  0 empty empty (node 0 empty empty empty (tip 10394123) (tip (-2580822596399))) empty (node 0
  empty empty (tip (-6482892039371)) (tip 204370983255) empty)) empty (node (-63372228869597)
  empty (tip 1810364526500) empty (tip 6240145195223) (node (-12868447624420) empty empty empty
  (tip (-877391183704)) empty)) empty (node (-9622646221727) empty (tip (-1272848687239)) (node
  (-20210589762627) empty empty empty (tip 2326751310933) empty) (tip 6652538966114) empty))
  (node 0 empty (tip 46252490018273) empty (node 0 empty (tip (-4952032876156)) empty empty
  empty) empty) empty (node (-165167610581514) empty empty empty (node 0 empty (tip
  (-10940522262872)) empty empty empty) empty)) empty) (node 754367193233951 empty empty (node
  (-142918926006386) empty empty empty (tip 1747919391920) empty) (node 76540711901624 empty
  empty (node (-73512553342884) empty (tip 24782946311744) empty empty empty) empty empty)
  empty) empty (node (-1377859584216561) empty (node 1239435610344532 empty empty (node
  73215141981085 empty empty empty (node (-12826641795729) empty empty empty empty (tip
  (-10344489744612))) (tip (-31442863377112))) (node 0 empty empty (node 54965363505022 empty
  empty empty empty (tip (-10344509324302))) empty (node 0 empty empty (tip 24327824741792)
  empty empty)) (tip 40107546770251)) (node 0 empty (tip 177860425059069) empty (node 0 empty
  (tip 22923878333167) empty empty empty) (tip (-20658359804918))) empty (node
  (-486698036265785) empty (tip 175763257299784) empty empty empty)) empty) empty empty) empty
  empty empty)

theorem g45_eq : rect cols4 cols5 = g45 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g46 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node 17425802243173 (node 0 empty
  (node 54192148439937 empty empty (tip (-3567719234723)) empty empty) (node (-9141366322954)
  empty (tip 9054494739826) empty (tip (-3258306013801)) empty) (node 10633513939086 empty (tip
  26560454624337) empty empty (tip (-1472475244241))) empty) (node 0 empty empty empty (tip
  29085516765286) empty) empty (node (-35189543165681) (node 0 empty (tip 33566685435449) (tip
  (-3567713065825)) empty (tip (-1472477324565))) (node 56373864965841 empty empty (tip
  (-3567716105093)) empty empty) (node (-20616092603735) empty (tip 9054483540786) empty empty
  empty) empty (node (-14023898401150) empty (tip 22009142213555) (tip (-3567719545195)) empty
  empty)) empty) empty empty) (node 0 empty (node 0 (node 0 empty (node 0 empty empty (tip
  (-2329209061757)) (tip 76142264738415) empty) (node 0 empty (tip 11418104324085) empty empty
  empty) empty empty) empty empty (node (-176595347714160) (node 0 empty (tip 11418063537861)
  (node 26672107570616 empty (tip 8485038169195) empty empty empty) empty (node 0 empty empty
  (tip 583596209257) empty empty)) (node (-4968617422239) empty empty (tip (-2329161968244))
  empty (tip 7675456913252)) (node 10849731994594 (node 0 empty (tip 8485036218406) empty empty
  empty) (tip 20794089362141) empty (tip (-10309018656586)) (node (-1731311515786) empty (tip
  4238074658956) empty empty empty)) empty (node (-19275868425042) (node 0 empty empty (tip
  583604708016) empty empty) (tip 11418069689866) (tip 24592499677684) empty empty)) empty)
  empty (node 0 (node 0 empty empty (node 0 empty empty empty (tip 7928004878173) empty) (node 0
  empty (tip (-53767471161762)) (tip (-293261681450)) empty empty) empty) (node 194025934804144
  (node 0 empty (node 0 empty empty (tip 26697266484263) (tip (-132139795293)) empty) (node
  (-22857012665254) empty empty empty (tip 2604879) (tip (-2580830550987))) (node 0 empty (tip
  8485053158967) empty empty empty) (node (-12155834508662) empty empty (tip (-6482877857865))
  (tip 204377176053) empty)) empty (node (-116486362918142) (node 0 empty empty empty (tip
  (-2952199)) (tip (-2580831093355))) (node 15211202209451 empty empty empty (tip
  (-132119881088)) empty) empty (node 8284331139491 empty (tip 8485048860534) empty empty empty)
  (node (-13121784656704) empty (tip 8485038717427) empty (tip 6787938011097) empty)) (node
  38929647586569 empty empty (tip (-293240787547)) empty empty) (node (-246879428727) (node 0
  empty empty (tip (-6482885508063)) (tip 204372174270) empty) (tip (-1272851144695)) (node
  (-35712030230850) empty empty empty (tip 2326759589222) empty) (tip 14580567118854) empty))
  (node 0 empty empty empty (node 0 empty (tip (-4952029658190)) empty empty empty) empty) empty
  (node (-3051050306149) (node 0 empty empty empty (node 0 empty empty empty empty (tip
  583606826828)) (node 0 empty (tip (-22936157488276)) empty (tip 1806308839765) empty)) (node
  64079206938427 empty empty (node 2950216645805 empty empty empty (tip (-4872793718920)) (tip
  583606867336)) (node 6496874663017 empty empty empty empty (tip 583606086761)) (node
  5944168438750 empty empty empty (tip 1806317853982) empty)) (tip (-682985518410)) (node 0
  empty (tip (-10940515358798)) empty empty empty) empty)) empty) empty empty) empty (node 0
  (node 0 empty (node 0 empty empty (node (-10422546709609) (node 0 empty empty empty (node 0
  empty (tip 8485055109777) empty empty (tip 583598328065)) empty) empty empty (node
  (-1889751925971) empty (tip 9376027890566) (tip (-10309033620499)) empty (node 6171538531725
  empty (tip 4238087090290) empty empty empty)) empty) (node 0 empty (node 0 empty empty (tip
  7675467210608) empty empty) empty empty empty) empty) (node 0 empty (node 13530870892749 (node
  0 empty empty empty (node 0 empty empty (tip (-132131595425)) empty (tip 1806310489915))
  empty) empty empty (node (-27809930789562) empty (tip (-4255911337612)) (tip (-8832286963666))
  empty (node (-12476489947427) empty empty (tip (-5741333980739)) empty empty)) empty) empty
  (node 21061140384627 (node 0 empty (node 0 empty empty (tip 26697282456240) empty empty) empty
  empty (node 0 empty (tip (-22936154404620)) empty empty empty)) (node (-113126090065058) empty
  empty (tip 65526529765089) (tip (-16310607504995)) (node (-8865566100800) empty empty (tip
  18397838820155) empty empty)) (node 0 empty (tip (-21621062617166)) empty empty (tip
  18629599657128)) empty (node (-2565473093569) empty (tip (-49175454627133)) empty empty
  empty)) empty) (node 0 empty (node 0 empty empty (node (-72212664967338) empty (node
  13400812241165 empty empty empty (tip (-132111681191)) empty) empty (node (-5883772617712)
  empty (tip 8485050811339) empty empty empty) (node (-253311402404) empty (tip 8485040668217)
  empty (tip 7665349357463) empty)) empty (tip (-250701318857))) empty empty (node 0 empty (node
  64079233274104 empty empty (node 2950217755960 empty empty empty (tip (-4872799536595)) (tip
  583598368563)) (node 6496877823768 empty empty empty empty (tip 583597588003)) (node
  5944148512137 empty empty empty (tip 1806319504113) empty)) (tip (-682980219689)) empty
  empty)) empty) (node 0 empty empty (node 0 empty empty empty (tip 21090074582240) empty) (node
  (-94889792658377) empty (node 0 empty empty empty empty (tip 18232720053050)) (node
  147251248662701 empty (node (-6418356833667) empty empty empty (tip (-10309027606131)) empty)
  empty (node (-17954729510511) empty (tip (-4255938632862)) empty empty empty) (node
  (-6197910066741) empty (tip (-14534810629352)) empty (tip (-10309027960271)) empty)) empty
  (node (-55963370979265) empty empty (tip 32631111844194) empty empty)) empty) empty (node
  64520059432123 empty (node 416190628952232 empty empty (node (-172581437610791) empty (node 0
  empty empty empty (tip (-8832251345115)) (tip 7675462386670)) empty (node 2356217971255 empty
  (tip 9376018556765) empty empty (node (-1731315331500) empty (tip 4238082244212) empty empty
  empty)) (node (-18676253352193) empty (tip 9376003098979) empty (tip 8945044492108) empty))
  (node 0 empty empty (tip (-21498377197024)) empty (tip 12184428025878)) (node 81395308320495
  empty (node 0 empty empty (tip 7675463819198) empty empty) (node (-106594575263549) empty
  empty empty (tip 7902857450205) empty) (node 17449038161499 empty empty (node (-1731301557362)
  empty (tip 4238081477403) empty empty empty) empty empty) empty)) (node 0 empty (node
  13530975015518 empty empty empty (node 0 empty empty empty empty (node (-7911473277820) empty
  empty (tip (-5741315347073)) empty empty)) (node (-6311512615612) empty empty empty (tip
  (-4564982376980)) empty)) empty empty (node (-10327137608192) empty (tip (-35000534685502))
  (node 0 empty (tip (-21621054008420)) empty empty empty) (node 0 empty (tip (-18338310982174))
  empty empty empty) empty)) empty (node 78183996610049 empty (node 153907647255604 empty empty
  (node 6053337469045 empty empty empty (tip (-14938371148660)) empty) (node 0 empty empty (node
  (-5171955904345) empty empty empty empty (tip (-20021578))) empty empty) empty) (node 0 empty
  (tip 4625416026900) empty empty empty) empty empty)) empty) empty empty) empty empty empty)

theorem g46_eq : rect cols4 cols6 = g46 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g47 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node 0 empty (node 6455814218368
  (node 0 empty empty (tip (-3567712880190)) empty empty) empty (node (-2887588225699) empty
  empty empty (tip (-3258287081448)) empty) (node (-4190824766065) empty empty (tip
  (-7135427993123)) empty empty) empty) empty (node 0 (node 0 empty empty (tip (-3567721302023))
  empty empty) (node 8646359639341 empty empty (tip (-3567714447634)) empty empty) (node
  (-10422063635998) empty (tip 9054490005058) empty empty (tip (-3258298004327))) empty (node
  (-730379075579) empty (tip 7573690704704) (tip (-3567711845367)) empty empty)) empty) empty
  empty) (node 0 empty (node 0 empty empty (node (-4467506985021) (node 0 empty (tip
  11418088925161) empty (node 7928017181833 empty (tip 8485051955222) empty empty (tip
  583602869808)) empty) (node 10747971961624 empty empty empty (tip 83817671825106) empty) empty
  (node (-21522662452710) (node 0 empty (tip 8485050004412) empty empty (tip 583611368567)) (tip
  32212130729736) (tip (-10309031359659)) empty (node 6171535774243 empty (tip 4238078918764)
  empty empty empty)) empty) (node (-10422565097075) (node 0 empty (tip 11418085509445) (node 0
  empty empty empty empty (tip 583592411023)) empty (node 7927984115243 empty (tip
  8485043009013) empty empty empty)) (node 42100774211994 empty empty (tip 5346255113351) empty
  (tip 76142307095634)) (node (-27844195035493) (node 0 empty empty empty empty (tip
  583600909794)) (tip 11418109572016) empty empty (tip 7902843445169)) empty (node
  (-43458179170015) (node 0 empty (tip 8485041058220) empty empty empty) (tip 20794098018247)
  (node 14958335522784 empty (tip 4238086747452) empty empty empty) (tip (-10309027902802))
  empty)) empty) empty (node 0 empty (node 0 empty empty empty (node (-5450864751336) empty
  (node 16086125818814 empty empty (tip 26697251068913) empty empty) (node (-8976413603407)
  empty (tip 8485027744107) empty empty empty) empty (node 0 empty (tip 8485036327070) empty
  empty empty)) (node 0 empty (node 28823779636909 empty empty (tip 26697278952706) (tip
  (-132136142698)) empty) (node (-22068071522835) empty (tip 8485044249109) empty (tip
  7665333305455) empty) (node (-7055317359626) empty (tip 8485055378670) empty empty empty)
  empty)) (node 188626302241 empty (node 18352958908076 empty empty empty (tip 7928003073860)
  empty) empty (node 37260895222596 empty (tip (-53767327468184)) empty empty empty) (node 0
  empty empty empty (tip 7927995314025) empty)) empty (node 0 empty (node 50951011134653 empty
  empty (tip (-15501508673567)) (tip 7928003321227) empty) (node (-46567012806) empty (node
  19875225873122 empty empty empty (tip (-4872807009200)) (tip 583606653695)) empty (node
  13693890190880 empty empty empty empty (tip 583610157973)) (node (-1515998791952) empty (tip
  (-22936207540037)) empty (tip 1806319192880) empty)) (node 24831555511527 empty (node
  (-45987810211365) empty empty empty empty (tip 583611157378)) (node (-293237436056) empty
  empty empty empty (tip 583604679390)) empty (node 8640915527066 empty (tip (-22936107341179))
  empty empty empty)) empty)) empty) empty empty) empty (node 0 (node 0 empty empty empty (node
  0 empty (node 0 empty empty empty (node (-5450840494875) empty (node 16086132845196 empty
  empty (tip 26697267040925) empty empty) (node (-8976418497339) empty (tip 8485029694902) empty
  empty empty) empty (node 0 empty (tip 8485038277859) empty empty empty)) (node 0 empty (node
  28823786172143 empty empty (tip 26697294924657) (tip (-132127942816)) empty) (node
  (-22068085191445) empty (tip 8485046199910) empty (tip 7665343190639) empty) (node
  (-7055305233994) empty (tip 8485057329491) empty empty empty) empty)) empty empty (node 0
  empty empty (node 0 empty (node 19875237108321 empty empty empty (tip (-4872812826903)) (tip
  583598154936)) empty (node 5765878721416 empty empty empty empty (tip 583601659223)) (node
  (-1516025314419) empty (tip (-22936204456431)) empty (tip 1806320843030) empty)) (node
  8107598876501 empty (node 7779796343043 empty empty empty empty (tip 583602658622)) (node 0
  empty empty empty empty (tip 583596180621)) empty (node 8640902719896 empty (tip
  (-22936104257397)) empty empty empty)) empty)) empty) (node 117009615960434 empty empty (node
  (-29211026359764) empty (node 0 empty empty empty (tip 24031257906296) empty) empty (node
  27591050195664 empty (tip 4259652950239) (tip (-19285872956552)) empty (node 16734735010753
  empty (tip 1838070844966) empty empty empty)) empty) (node (-6482134046860) empty (node
  1743245848790 empty empty (node 18425558777146 empty empty empty (tip (-10309011642701))
  empty) (node 0 empty empty (tip (-16310519056974)) empty empty) (node 0 empty empty empty (tip
  (-10309026157712)) empty)) (node (-84800307301454) empty empty empty empty (tip
  17333062188832)) empty (node 40723175018959 empty (node 33372685674086 empty empty empty (tip
  (-10309029608271)) empty) (node 17712078503738 empty (tip (-127242725782)) empty (tip
  (-10309026523460)) empty) (node (-34057037267561) empty (tip (-4255914263778)) (tip
  (-16310651144617)) empty empty) empty)) empty) empty (node 0 empty (node 59930607653585 empty
  empty (node 3834015893294 empty (node 0 empty empty empty (tip 7675450832428) empty) empty
  (node (-19338777947177) empty empty empty empty (tip 7902848399383)) (node 17748758845283
  empty (tip 9376027796024) empty (node (-1731321663304) empty (tip 4238083830722) empty empty
  empty) empty)) (node 0 empty (node 0 empty empty (tip 73201924858455) empty (tip
  7675453780094)) (node (-21773655329294) empty (tip 9375990597770) empty empty (node
  6171547569993 empty (tip 4238075827685) empty empty empty)) empty (node (-4455197196587) empty
  (tip 9375995187569) (node 6171546069014 empty (tip 4238076001124) empty empty empty) empty
  empty)) (node (-13273632876186) empty (node 0 empty empty (tip 65526570365787) (tip
  (-1156829887825)) empty) (node (-42785310262249) empty (tip 9376005714867) empty (node
  822968035383 empty (tip 4238077005579) empty empty empty) empty) (node (-33641121818634) empty
  empty (tip 7902846501056) empty empty) empty)) (node 0 empty (node 35449734647216 empty empty
  (node 0 empty empty empty empty (tip 18629608751816)) (node 0 empty empty empty empty (tip
  (-4564986950490))) (node (-7422420638455) empty empty empty (node (-9828878677194) empty empty
  (tip (-5741329344135)) empty empty) empty)) empty (node 0 empty (node (-142688848679527) empty
  empty empty empty (node (-8865627724430) empty empty (tip 18397795911890) empty empty)) (node
  0 empty (tip (-21621058739286)) empty empty (tip 18629577243378)) empty (node (-2598053879496)
  empty (tip (-67513738251993)) empty empty empty)) (node 32952697147368 empty (node
  (-95293648796950) empty empty empty (node (-8865559443196) empty empty (tip 18397851421672)
  empty empty) empty) empty (node 0 empty (tip (-49175543410874)) empty empty empty) empty))
  empty (node (-20624276486834) empty (node 115615602869951 empty empty (node (-43103544905803)
  empty empty empty (node (-22842054396987) empty empty empty empty (tip (-25388727))) empty)
  (node 0 empty empty (tip (-14938389459138)) empty empty) empty) (node 0 empty (tip
  40910527249875) empty empty empty) empty empty)) empty) empty empty) empty empty empty)

theorem g47_eq : rect cols4 cols7 = g47 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g55 : Table :=
  (node 3784903011733141 empty (node (-1125796714826574) (node 0 empty empty (node 0 empty (node
  0 empty empty (node 14449796777922 empty (tip (-35432427468340)) empty (node 55830491455042
  empty empty empty empty (tip (-22741639085518))) empty) (node 0 empty empty (node
  (-17508994033066) empty empty empty empty (tip (-22741509613030))) empty (node 0 empty empty
  (tip (-24346199859284)) empty empty)) empty) empty (node 0 empty (node 0 empty empty (node
  18893338778060 empty empty empty empty (tip (-44886004635566))) empty (node 0 empty empty (tip
  (-2010523049738)) empty empty)) (node (-69667106257282) empty (node 34130381878462 empty empty
  empty empty (tip (-44886073059606))) empty (tip 11371206164888) (node (-44796304208024) empty
  (tip (-18327188880184)) empty empty empty)) empty (node 0 empty (node 0 empty empty (tip
  (-18475692716612)) empty empty) (node (-60316308442570) empty (tip (-18327122051782)) empty
  empty empty) empty empty)) empty) empty empty) empty (node (-267843450193926) (node 0 empty
  (node 0 empty empty empty (node 0 empty (node 34901019649700 empty empty (node
  (-12225832404692) empty empty empty empty (tip 11361303206782)) (tip 20924493357876) (node
  (-12225831730904) empty empty (tip 11361295829098) empty empty)) (node 0 empty (node
  15494988294506 empty empty empty empty (tip 11361251297538)) empty empty (node 0 empty (tip
  8476097589004) empty empty empty)) empty (node 0 empty (node 15494964933742 empty empty (tip
  11361243919870) empty empty) (node 0 empty (tip 8476084249380) empty empty empty) empty
  empty)) empty) empty (node 0 empty (node 0 empty empty (node 0 empty empty empty (node
  21976580986930 empty empty empty empty (tip (-3543257174568))) (node 0 empty empty empty (tip
  4653559670358) empty)) (node 126346188183318 empty (tip (-14925079883938)) (node
  (-23097653970544) empty empty empty empty (tip (-3543290364590))) empty (node 15515822606140
  empty empty (tip (-22150869959134)) empty empty)) (node 0 empty empty (node 0 empty empty
  empty (tip (-1754688837936)) empty) (node 30516228400664 empty empty (tip (-22150817976424))
  empty empty) empty)) empty empty empty) empty) (node 3856559092469274 empty empty (node
  305295306617602 empty empty empty (tip (-106735779315734)) empty) (node (-1299675082429224)
  empty empty (tip 2996811923074) empty (tip (-336137522304640))) empty) empty (node
  (-223783476270088) empty (node 1662036685032500 empty empty (tip (-78973734995986)) (node 0
  empty empty (tip (-21002796410686)) empty empty) (tip (-301827903167104))) (node 0 empty (tip
  138566302946316) empty (node 0 empty (tip 53701558925144) empty empty empty) (tip
  (-31506266778892))) empty (node (-51774634096914) empty (tip 351526768884078) empty empty
  empty)) empty) empty empty) empty empty empty)

theorem g55_eq : rect cols5 cols5 = g55 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g56 : Table :=
  (node 0 empty (node (-583254915038724) (node 0 empty (node 48031148401461 (node 0 empty empty
  (tip 3326101382836) empty empty) empty (node (-90321929813784) empty (node 68901951176226
  empty empty (tip 25868931829067) (node (-29714177525985) empty empty empty empty (tip
  (-627031438222))) empty) empty (node (-64553197475267) empty (node 44799395669361 empty empty
  empty empty (tip (-627090685561))) empty empty (node 0 empty (tip 14435407429760) empty empty
  empty)) empty) empty empty) (node 102196753676248 (node 0 empty (tip 90449290263041) (node 0
  empty (tip 50710606197578) empty (tip (-42594221517473)) empty) (node (-35085625798011) empty
  (tip 42807975439846) empty empty (tip (-35067727741876))) empty) (node 93086275776186 empty
  empty empty (node (-71150014764668) empty (node 8725250614390 empty empty (tip 4940901042348)
  (tip 5231129429962) (node (-11053835278849) empty empty (tip 5680644242543) empty empty))
  empty empty (node 0 empty (node 7747487861228 empty empty (tip 5680618287918) empty empty)
  (node 0 empty (tip 4238044877522) empty empty empty) empty empty)) empty) empty (node
  (-249815091001526) empty (node 83043079339809 empty empty (node 0 empty empty empty (node
  10988322555004 empty empty empty empty (tip (-1771638330529))) (node 0 empty empty empty (tip
  2326788113499) empty)) (node 63173073850200 empty (tip (-7462531035835)) (node
  (-11548780116957) empty empty empty empty (tip (-1771654925560))) empty (node 7757868844919
  empty empty (tip (-11075426160176)) empty empty)) (node 0 empty empty (node 0 empty empty
  empty (tip (-877354696469)) empty) (node 15258074120154 empty empty (tip (-11075400168855))
  empty empty) empty)) empty empty (tip (-67231328217434))) empty) empty empty) empty (node
  (-525188150941534) (node 0 empty (node 0 empty empty (node 0 empty (node 8725311895122 empty
  empty (tip 5231136115344) (node (-6112921786076) empty empty empty empty (tip 5680654281261))
  empty) empty (node 0 empty (node 7747522922491 empty empty empty empty (tip 5680628326608))
  empty empty (node 0 empty (tip 4238057308855) empty empty empty)) empty) (tip
  (-1139754898421)) empty) (node 0 empty (node 83858308184970 empty empty (node 14068799895980
  empty (tip (-10153099941555)) empty (node 15199759992778 empty empty empty empty (tip
  3864802309852)) empty) (node (-23669894625202) empty empty (node 551360180056 empty empty
  empty empty (tip 3864808143673)) empty (node 0 empty empty (tip (-5741288101775)) empty
  empty)) empty) empty (node (-84886170643266) empty (tip 65975442743084) (node 143199931704092
  empty (tip (-75550362312791)) empty (tip 21592720665985) (node 1516994613491 empty (tip
  (-28585215994698)) empty empty empty)) empty (node (-21575960206945) empty (node 0 empty empty
  (tip 18397846657332) empty empty) (node 78515471204518 empty (tip (-28585214199850)) empty
  empty empty) empty empty)) empty) (node 0 empty (node 74040937957171 empty empty empty empty
  (tip (-16143397435680))) (node 0 empty (tip 26783536607458) empty empty (tip
  (-14049452324093))) empty (node (-57704646630232) empty (tip 26240849191023) empty empty
  empty)) empty) (node 101189063640982 empty empty (node (-5468522762606) empty empty empty
  (node (-25592888551333) empty (node (-22809091964296) empty empty (tip 5231136094418) empty
  empty) (node 14828485999122 empty (tip (-10153102151193)) empty empty empty) empty (node
  5160261037715 empty (tip (-7369422616972)) (tip 5231125907247) empty empty)) empty) (node
  (-387312876039333) empty (node (-45686807074053) empty empty (tip 32241136646528) empty (node
  (-43128660251328) empty empty (tip 14519378943780) empty empty)) (node 18068323512506 empty
  (tip 8725296213894) empty empty empty) empty (node (-13363508941128) empty (node
  (-6399780806370) empty empty (tip 14519298274023) empty empty) (node 49753174988979 empty (tip
  (-159156937266)) empty empty empty) empty empty)) empty) empty (node (-14106842148327) empty
  (node 59455943527766 empty empty (node 9453283846019 empty (node 0 empty empty empty (tip
  4940908644508) (node (-11053838571290) empty empty empty (tip 5680648947500) empty)) empty
  empty (node (-3750315462678) empty (node 7747513513218 empty empty empty (tip 5680622992853)
  empty) empty (node 0 empty (tip 4238052462779) empty empty empty) empty)) (node 0 empty empty
  (tip 31116500532086) empty (node 22231521348748 empty empty (tip 12339206858407) empty empty))
  (node (-190076646911620) empty (node 0 empty empty (node (-11053834024538) empty empty empty
  (tip 5680656171938) empty) (tip 5492316105618) empty) (node 5545788396116 empty (node
  7747491389970 empty empty empty (tip 5680630217307) empty) empty (node 13648180229282 empty
  (tip 4238051695955) empty empty empty) empty) (node (-1927147901823) empty empty (tip
  12339233586471) empty empty) empty)) (node 0 empty (node 199590966003771 empty empty (node 0
  empty empty empty (tip 9212851929283) (node 5986961144775 empty empty empty (tip
  3864833087617) empty)) empty (node 4241053794138 empty empty (node 0 empty empty empty (tip
  3864838921400) empty) (node (-8482713143570) empty empty (tip (-5741269468107)) empty empty)
  empty)) empty empty (node 846609631502 empty (node 58368631790533 empty empty empty (tip
  5314997958297) empty) empty empty empty)) empty (node 4266701675833 empty (node 0 empty empty
  (node (-37488952626538) empty empty empty (node 2984080371930 empty empty empty empty (tip
  21797147)) (node 0 empty empty empty (tip 3532019) empty)) (node 0 empty empty (tip
  2643468341627) empty empty) (node 0 empty empty (node 0 empty empty empty (tip (-876456))
  empty) empty empty)) (node 0 empty (tip 61912500865992) empty empty empty) (node 0 empty (node
  0 empty empty (tip 2643477096975) empty empty) empty empty empty) empty)) empty) empty empty)
  empty empty empty)

theorem g56_eq : rect cols5 cols6 = g56 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g57 : Table :=
  (node 0 empty (node 133510671998881 (node 0 empty (node 111007767407680 (node 0 empty empty
  (tip (-63086327670137)) empty empty) empty (node (-171639622026532) empty empty empty (tip
  (-100920135196876)) empty) empty empty) (node (-54109010843721) (node 0 empty empty (node 0
  empty (tip 14354077255593) empty (tip (-9180407150076)) empty) (node (-103286849165036) empty
  (tip 43062241477545) (tip (-25887330934831)) empty (tip (-16706914434895))) empty) (node
  179275190244124 empty empty (node 0 empty (node 8725289774896 empty empty (tip 5231132091056)
  (node (-6112914012765) empty empty empty empty (tip 5680657561037)) empty) empty (node 0 empty
  (node 7747507955126 empty empty empty empty (tip 5680631606377)) empty empty (node 0 empty
  (tip 4238049137339) empty empty empty)) empty) (node (-119143357433514) empty (node
  8725285657966 empty empty (node (-11053825749587) empty empty empty empty (tip 5680648323615))
  (tip 5231128035438) (tip 4940899576208)) (node 0 empty (node 7747509114618 empty empty empty
  empty (tip 5680622369000)) empty empty (node 0 empty (tip 4238056966018) empty empty empty))
  empty empty) empty) empty (node (-374936681149844) empty (tip 98202523475504) empty empty (tip
  (-74321730027856))) empty) empty empty) empty (node (-382695931099397) (node 0 empty (node 0
  empty empty (node (-8849915321230) empty empty empty (tip (-25887308826550)) empty) (node
  (-74957345171065) empty empty (tip 13005196626017) empty (tip (-21620647769056))) empty) (node
  0 empty (node 68782739397122 empty empty empty (tip (-21611954331832)) empty) empty (node
  (-51976924297869) empty (tip 53024384541202) empty empty (tip (-9782727616268))) empty) (node
  0 empty (node 145732893548148 empty empty (tip (-10937065062444)) empty (tip
  (-29138419339057))) (node 0 empty (tip 61468504006227) empty empty (tip (-21575953116175)))
  empty (node (-65252847894776) empty (tip 61923224017707) (tip 13005242448334) empty empty))
  empty) (node 0 empty empty (node 36343936866772 empty (node (-27135551611216) empty empty
  (node 8861253624702 empty empty empty (tip 21592764209580) empty) (node 143652427543563 empty
  empty (tip 10462241094673) empty (tip 18869209271019)) empty) empty (node 22870863971712 empty
  (node (-2581689840762) empty empty (tip 5231137851096) empty (tip 18869138795819)) (node
  17908008193261 empty (tip (-10153101154857)) empty empty (tip 21592705771082)) empty (node
  8488126253938 empty (tip (-5531428540516)) (tip 5231130148301) empty empty)) empty) (node 0
  empty (node 41877825814996 empty empty (node (-20140624909437) empty empty empty empty (tip
  13423786626347)) empty (tip 147425652364465)) (node 19298543737563 empty (node 40381905424577
  empty empty empty empty (tip 13423707955482)) empty empty (node 13801299680334 empty (tip
  14248448848266) empty empty empty)) empty (node (-126960445042005) empty (tip 8725280017556)
  (tip 49307381118749) empty empty)) empty) empty (node 465981107745580 empty (node 0 empty
  empty (node 0 empty (node 0 empty empty empty (node (-10502473937937) empty empty empty empty
  (tip 5680653229447)) (tip 83456457638880)) empty (node (-4259943820747) empty (node
  7747527758130 empty empty empty empty (tip 5680627274788)) empty empty (node 11797209633600
  empty (tip 4238054049312) empty empty empty)) (node (-65415737210356) empty (tip
  7747502206914) empty (tip 15160260053667) empty)) (node 0 empty (node 0 empty empty (node
  (-6112903830680) empty empty empty empty (tip 5680650774207)) empty (node 72402484812864 empty
  empty (tip 5680653691061) empty empty)) (node 21497045040276 empty (node 7747488407836 empty
  empty empty empty (tip 5680624819586)) empty empty (node 11797181665448 empty (tip
  4238046219698) empty empty empty)) empty (node 6584289598584 empty (node 7747481272070 empty
  empty (tip 5680627736459) empty empty) (node 0 empty (tip 4238046046287) empty empty empty)
  empty empty)) (node 0 empty (node 0 empty empty (tip 4940910573845) (node (-11053837122900)
  empty empty (tip 5680649539727) empty empty) empty) empty (node 0 empty (node 0 empty empty
  (tip 5680623585087) empty empty) (node 0 empty (tip 4238047224157) empty empty empty) empty
  empty) empty)) (node 0 empty (node 0 empty empty (node 0 empty empty empty (node 5986960418968
  empty empty empty empty (tip 3864819400899)) (tip 10729857149451)) (node 0 empty empty (node 0
  empty empty empty empty (tip 3864825234701)) empty (node 0 empty empty (tip (-5741283465168))
  empty empty)) (node (-7360115110000) empty empty empty (tip 5315002889788) empty)) empty (node
  0 empty (tip 23238953459258) (node 0 empty (tip (-75550275249340)) empty empty (node
  1516950900789 empty (tip (-28585223308933)) empty empty empty)) empty (node 602957930315 empty
  (node 7181268210532 empty empty (tip 18397803749067) empty empty) (node 0 empty (tip
  (-28585221514184)) empty empty empty) empty empty)) (node 0 empty (node 54693731974945 empty
  empty empty (tip (-10400160868659)) empty) (node 0 empty (tip (-75550501626064)) empty (node 0
  empty (tip (-28585255486680)) empty empty empty) empty) (node 0 empty (node 7181268722697
  empty empty (tip 18397859258889) empty empty) (node 0 empty (tip (-28585253691749)) empty
  empty empty) empty empty) empty)) empty (node 0 empty (node 0 empty empty empty (node 0 empty
  empty (node (-14686027255575) empty empty empty empty (tip 16430006)) empty (node 0 empty
  empty (tip (-1548360)) empty empty)) (node 0 empty empty empty (node 0 empty empty (tip
  (-5956867)) empty empty) empty)) (node 0 empty empty empty (node 0 empty (tip 15573364814371)
  empty empty empty) empty) (node 0 empty empty (node 0 empty (tip 15573374703976) empty empty
  empty) empty empty) empty)) empty) empty empty) empty empty empty)

theorem g57_eq : rect cols5 cols7 = g57 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g66 : Table :=
  (node 834111631429232 empty (node (-28943397250180) (node 0 empty (node 167716582925624 empty
  empty (tip (-47339787175818)) empty empty) (node (-175665245017510) (node 0 empty (node
  49044623269478 empty empty (tip (-10937041245902)) (tip (-65700680761634)) empty) empty (node
  (-90509865335062) empty (tip 90203702906846) (tip 26010382598320) empty (tip 8533432247688))
  empty) (node 150585156913118 empty empty empty (tip (-30788382727640)) empty) empty (node
  (-230673815410846) (node 0 empty (tip 28453895407166) empty empty (tip (-18360851908412)))
  (node 154809999209716 empty empty empty empty (tip (-18360852187070))) (node (-13239258020148)
  empty (tip 24858921360064) empty empty (tip (-18360852148692))) empty (node (-105672080694172)
  empty (tip 23773545195022) empty empty empty)) empty) empty empty) empty (node
  (-320508298614782) (node 0 empty (node 0 empty empty (node (-42030268099280) empty empty empty
  (tip (-4507256982380)) empty) (node (-125334086563942) empty empty (tip (-21874101776938))
  empty (tip 4962069247658)) empty) empty (node 0 empty (node 203913211512924 empty empty (tip
  (-27851968559040)) empty empty) (node 0 empty (tip 93059685717184) empty empty empty) empty
  (node (-19230973263096) empty (tip 91752538202150) (tip (-23664101724966)) empty empty))
  empty) (node 474909161382706 empty empty (tip (-27851968559080)) (tip (-84124908473602))
  empty) empty (node (-187644244761046) empty (tip 91752582174234) empty empty (tip
  (-48179983186764))) empty) empty empty) empty empty empty)

theorem g66_eq : rect cols6 cols6 = g66 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g67 : Table :=
  (node 0 empty (node (-18631571370240) (node 0 empty (node 25492391588501 empty empty (tip
  (-33684150079792)) empty empty) (node (-89959493193146) (node 0 empty (node 49044638975560
  empty empty (tip (-6962988808848)) (tip (-17900063058215)) empty) (node 0 empty (tip
  14354100200226) empty empty empty) (node 0 empty (tip 14354087806135) empty empty empty)
  empty) (node 296507327131736 (node 0 empty empty empty (tip (-25887328027925)) empty) empty
  (node (-8849905480375) empty empty empty (tip (-25887305919666)) empty) (node
  (-67533466196889) empty empty (tip 13005183448085) empty (tip (-21620630414169))) empty) empty
  (node (-56958106363847) (node 0 empty (tip 28708166551128) empty empty (tip
  (-16706899174121))) (node 300347908277296 empty empty (tip (-17900030866594)) empty (tip
  (-30632893145299))) (node (-24775286343061) empty (tip 75822596718293) empty empty (tip
  (-26444998946090))) empty (node (-94288343988933) empty (tip 76277334493619) (tip
  8136202256021) empty empty)) empty) empty empty) empty (node (-88047722344259) (node 0 empty
  (node 0 empty empty (node (-4379562220672) empty empty empty (tip (-2253605660173)) empty)
  (node (-82732706437861) empty empty (tip (-13925999837383)) empty empty) empty) (node 0 empty
  (node 34835499466347 empty empty empty (tip (-5468518110690)) empty) empty (node 1487850938307
  empty (tip 28708165941212) empty empty empty) empty) (node 0 empty (node 60912987452195 empty
  empty (tip (-24863026162513)) empty (tip (-2987515580190))) (node 0 empty (tip
  115247787242869) empty empty (tip (-4507220255256))) empty (node (-18692526541390) empty (tip
  45876271514539) (tip (-22769083732198)) empty empty)) empty) (node 236598695355962 empty empty
  (node (-5805975089176) empty empty empty (tip (-46199130915512)) empty) (node
  (-82451019435993) empty empty (tip (-36654822634874)) empty (tip (-38522724512083))) empty)
  empty (node (-155112873131371) empty (node 314729993025376 empty empty (node (-46409791740270)
  empty empty empty (tip (-2253624928971)) (tip (-7122656766807))) (node 0 empty empty (tip
  (-17900049100571)) empty (tip (-2387973418092))) (node (-98159436408151) empty empty (tip
  (-17900054137583)) (tip 2481001754209) empty)) (node 0 empty (node 269421976131520 empty empty
  empty empty (tip (-23664052329657))) empty (node 0 empty (tip 62692488081963) empty empty (tip
  (-9738087650335))) (node (-75880898434661) empty (tip 120460725983286) empty empty empty))
  empty (node (-173685895885768) empty (node 272193121779068 empty empty (tip (-13925960665985))
  empty empty) (node 0 empty (tip 60883934161402) empty empty empty) empty empty)) empty) empty
  empty) empty empty empty)

theorem g67_eq : rect cols6 cols7 = g67 := by
  apply Table.eq_of_sameTree
  decide +kernel

def g77 : Table :=
  (node 713320832746732 empty (node (-245285313706538) (node 0 empty (node 156251756079790 empty
  empty (tip (-35800150641446)) empty empty) (node (-19822534108468) empty (tip 114832665750708)
  empty (node (-58745578211552) (node 0 empty (tip 28708177455770) empty empty empty) (node
  156251722353150 empty empty (tip (-13925963068378)) empty (tip (-21874136842240))) (node
  (-34819350468344) empty (tip 57416348109802) empty empty empty) empty (node 14996872573214
  empty (tip 57416317641086) (tip (-9738064616828)) empty empty)) empty) empty empty) empty
  (node (-254304258539452) empty (node 649921646473570 empty empty (node (-35800090275734) empty
  empty empty (tip (-34819364260158)) empty) (node (-176877049208610) empty empty empty empty
  (tip (-49310480463926))) empty) empty (node (-320353454829484) empty (node 577749584573418
  empty empty (node (-38408241899678) empty empty empty empty (tip (-14245319810496))) (node 0
  empty empty (tip (-13925990324968)) empty (tip (-9738087181280))) (node (-78604053456556)
  empty empty (tip (-8963981520290)) empty empty)) (node 0 empty (node 156251745267424 empty
  empty empty empty (tip (-21874131674736))) empty (node 0 empty (tip 28708170653922) empty
  empty empty) (node 14996844463138 empty (tip 57416310839172) empty empty empty)) empty (node
  (-17184688519904) empty (node 98636958875394 empty empty (tip (-21874136378704)) empty empty)
  (node 0 empty (tip 97426138222044) empty empty empty) empty empty)) empty) empty empty) empty
  empty empty)

theorem g77_eq : rect cols7 cols7 = g77 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r0 : Table :=
  (node (-21269730815294528) empty (node 21609977017824512 (node 0 empty (node
  (-5955520469050515) (node 0 empty (node (-263697321001881) (node 0 empty empty (tip
  (-88437481080063)) empty empty) empty (node (-572027943996062) empty empty empty (tip
  (-73969934000312)) empty) empty empty) (node 1477701939718558 (node 0 empty (tip
  44775539493577) empty (tip (-176874718325410)) empty) (node (-349882168093980) empty empty
  empty (tip (-73969759918948)) empty) empty (tip 73969934000312) empty) empty empty) empty
  (node (-1105024570929802) (node 0 empty (tip 3670146049098) empty (tip 73969759918948) empty)
  (node 110539797349286 empty empty (tip (-65764257855709)) (tip 176874718325410) empty) empty
  empty empty) empty empty) (node 0 empty (node 0 empty empty (node 0 empty (node
  (-357222448047067) empty empty (tip (-3670133903989)) empty empty) empty empty empty) empty
  empty) empty (node 0 empty empty (node 0 empty empty empty (node 0 empty empty (tip
  (-73969934000312)) empty empty) empty) empty empty) empty) empty empty) empty (node
  86757841433119128 (node 0 empty (node 0 empty empty (node 0 empty (node 0 empty empty (tip
  (-3670146049098)) empty empty) empty empty empty) empty empty) (node 0 empty (node 0 empty
  empty (node 0 empty (tip 44775539493577) empty empty empty) empty empty) empty (node 0 empty
  empty (node 0 empty empty empty (tip (-176874718325410)) empty) empty empty) empty) (node 0
  empty empty (node 0 empty empty empty (node 0 empty empty (tip (-73969759918948)) empty empty)
  empty) empty empty) empty) (node (-16891155863822544) empty empty (node (-747802122882735)
  empty (node (-311269984348887) empty empty (node (-3719309081616) empty empty empty (tip
  (-176874962160126)) empty) (node (-1254301183959916) empty empty (tip (-7340267807978)) empty
  (tip (-73969934000312))) empty) empty (node 1495604245765470 empty (node (-640475136175186)
  empty empty (tip (-7340292098196)) empty (tip (-73969759918948))) (node 45346202613992 empty
  (tip 89551078987154) empty empty (tip (-176874718325410))) empty empty) empty) empty empty)
  empty empty empty) empty empty) empty empty empty)

theorem r0_eq : Table.collect subtract rels0 = r0 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r1 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 (node 0 empty empty (node 0 empty empty empty
  (node (-265523577953566) empty (tip (-85033522503682)) empty empty (tip (-43508707983518)))
  empty) empty empty) empty (node 10195769289302552 (node 0 empty (node (-424988885127250) empty
  empty (tip 10309031326170) (tip 15976902732936) empty) (node 0 empty (tip 42256994038103)
  empty empty empty) (node 131957934608535 empty (tip (-106586210556367)) (tip 20618042319804)
  empty (tip 30774548845401)) empty) (tip (-1015181821163307)) empty (node 187830333491947 empty
  (tip 7340278042063) empty empty (tip 43508707983518)) empty) empty empty) (node
  (-10423239918158553) (node 0 empty (node 684992510754727 empty empty (node 0 empty (tip
  42256994038103) empty empty empty) empty empty) empty empty empty) (node 197627651975766 (node
  0 empty empty (tip (-10309031326170)) (tip (-15976902732936)) empty) empty (tip
  (-580359543064913)) (node (-238544145164902) empty (node 0 empty empty empty (tip
  (-7340278042063)) empty) (node (-20618042319804) empty empty empty (tip 20618042319804) empty)
  empty (tip (-30774548845401))) empty) empty (node 0 empty (node 0 empty empty (node 0 empty
  (tip (-106586210556367)) empty empty empty) (node 0 empty (tip (-85033522503682)) empty empty
  empty) empty) (node 0 empty empty empty (tip (-272863855995629)) empty) empty (node 0 empty
  empty (node 0 empty empty empty empty (tip 30774548845401)) (node 0 empty empty empty empty
  (tip (-43508707983518))) empty)) empty) empty empty) empty (node 0 (node 0 empty (node 0 empty
  empty (node 0 empty (tip (-435297916453420)) empty empty empty) (node 0 empty (node 0 empty
  empty empty (tip (-7340278042063)) empty) empty empty empty) empty) (node 0 empty (node 0
  empty empty (tip (-684992510754727)) empty empty) empty empty empty) (node 0 empty (node 0
  empty empty empty (node 0 empty (tip (-85033522503682)) empty empty empty) empty) (node 0
  empty empty empty (tip 111339892288731) empty) empty (node 0 empty empty empty (node 0 empty
  empty empty empty (tip (-43508707983518))) empty)) empty) (node (-9573152752199536) (node 0
  empty empty (node 0 empty (node 0 empty empty empty (tip 15976902732936) empty) empty (node 0
  empty (tip (-106586210556367)) empty empty (tip 30774548845401)) empty) empty empty) empty
  (node 0 empty empty empty (node 272863855995629 empty empty empty empty (node
  (-229355148012111) empty (tip (-85033522503682)) (tip (-7340278042063)) empty empty)) empty)
  (node 19146305504399072 empty (node (-1700174331918034) empty empty (tip (-1369985021509454))
  empty empty) (node (-1377191008814567) empty (node (-865954672987436) empty empty empty (tip
  20618062652340) (tip 15976902732936)) empty (node 0 empty (tip 84513988076206) empty empty
  empty) (node 101183385763134 empty (tip (-106586210556367)) empty (tip 20618042319804) empty))
  empty empty) empty) empty empty empty) empty empty) empty empty empty)

theorem r1_eq : Table.collect subtract rels1 = r1 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r2 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node 0 empty (node 0 (node 0 empty
  empty (tip 10309005158422) (tip 15976752720174) empty) empty (tip (-58417898171748)) (node
  (-870906750925352) empty empty (tip 20618052220956) empty (tip 51149526552306)) empty) empty
  (node 4560691934556894 (node 0 empty (tip (-106586135438154)) (tip 20618034846916) empty (tip
  30774592185819)) (node (-626532603003868) empty empty (tip 20618046400461) empty (tip
  51149642216824)) empty empty empty) empty) empty empty) (node 0 (node 0 empty (node 0 empty
  empty (tip (-10309005158422)) (tip (-15976752720174)) empty) (node 0 empty (node
  (-58417898171748) empty empty (tip 58417898171748) empty empty) empty empty empty) (node
  941950207102404 empty (tip 71043456177052) (tip (-20618052220956)) empty (tip
  (-51149526552306))) empty) (node 0 (node 0 empty empty empty (tip (-20618046400461)) empty)
  empty (node 0 empty empty empty (node 0 empty empty (tip 20618052220956) empty empty) empty)
  (node 0 empty (tip (-697575829792394)) empty empty empty) empty) empty (node
  (-4377867416876356) (node 0 empty (tip 71043226788526) empty empty (tip (-51149642216824)))
  (node 773814212034778 empty empty (tip (-20618034846916)) (tip (-880400347472932)) (tip
  (-30774592185819))) (node 3680291587083962 empty (node 0 empty empty (tip (-71043456177052))
  empty empty) empty empty (node 0 empty empty (tip 51149526552306) empty empty)) empty empty)
  empty) empty empty) empty (node 0 (node 0 empty (node 0 empty empty (node 0 empty empty empty
  (node 0 empty empty (tip 20618046400461) empty empty) empty) (node 0 empty (tip
  (-718193876192855)) (node 0 empty empty empty (tip 20618034846916) empty) empty empty) empty)
  (node 0 empty (node 0 empty empty (tip (-10309005158422)) empty empty) empty (node 0 empty
  empty (tip (-962568259323360)) empty empty) empty) (node 0 empty (node 0 empty empty (node 0
  empty (tip (-106586135438154)) empty empty empty) (tip (-901018382319848)) empty) (node 0
  empty (node 0 empty empty (tip (-71043226788526)) empty empty) empty empty (node 0 empty empty
  (tip 51149642216824) empty empty)) empty (node 0 empty empty (node 0 empty empty empty empty
  (tip 30774592185819)) empty empty)) empty) (node 0 (node 0 empty (node 0 empty empty (node 0
  empty empty empty (tip 15976752720174) empty) (node 0 empty empty (tip (-71043456177052))
  empty (tip 51149526552306)) empty) empty (node 0 empty (node 0 empty empty (tip
  (-71043226788526)) empty (tip 51149642216824)) (node 0 empty (tip (-106586135438154)) empty
  empty (tip 30774592185819)) empty empty) empty) empty empty (node (-3680291587083962) empty
  (node 941950207102404 empty empty (node (-15976752720174) empty empty empty (tip
  20618010316844) (tip 15976752720174)) (node 0 empty empty (tip 116835796343496) empty empty)
  (node (-993099733654710) empty empty (tip (-71043456177052)) (tip 20618052220956) empty))
  empty empty (node 3680291587083962 empty (node (-748725472009218) empty empty (tip
  (-71043226788526)) (tip 20618046400461) empty) (node (-911174939658751) empty (tip
  (-106586135438154)) empty (tip 20618034846916) empty) empty empty)) empty) empty empty empty)
  empty empty) empty empty empty)

theorem r2_eq : Table.collect subtract rels2 = r2 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r3 : Table :=
  (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node 0 empty empty empty (node 0
  empty empty (node 118913331393530 empty (tip 84513883773476) empty empty empty) empty (node
  196743319582586 empty (tip (-112495374299599)) (tip 20618035224809) empty empty)) empty) empty
  empty) (node 28922571309331112 (node 0 empty (node (-1836466844221550) (node 0 empty (node 0
  empty empty (tip 7289531158944) (tip 14579094243200) empty) (node (-11814379160717) empty (tip
  9634899727372) empty (tip 18174691940692) empty) (node (-68058307039926) empty (tip
  19269803310220) empty empty empty) empty) empty empty (node 0 empty (tip 84513883773476) empty
  empty empty) empty) (node 0 empty (node 0 empty empty (tip (-7289531158944)) empty empty)
  empty (node 0 empty empty (tip (-14579094243200)) empty empty) empty) (node 0 empty (node 0
  empty empty empty (tip 116836142913446) empty) empty empty empty) empty) (node 0 empty empty
  (node 0 (node 0 empty empty (node 0 empty (tip 9634899727372) empty empty empty) empty empty)
  empty empty (node 0 empty empty (node 0 empty (tip 19269803310220) empty empty empty) empty
  empty) empty) (node 0 empty empty empty empty (node 0 empty empty empty (tip 20618035224809)
  empty)) empty) empty (node 0 empty (node 0 empty empty empty empty (node 0 empty (tip
  (-112495374299599)) empty empty empty)) (node (-151235590533500) (node 0 empty empty (node 0
  empty empty empty (tip 18174691940692) empty) empty empty) (tip (-116836142913446)) empty
  empty empty) empty (node (-242231131685345) empty (node 67007562196840 empty empty empty empty
  (tip (-67007562196840))) (tip (-20618035224809)) (tip 129735757385746) empty)) empty) empty
  empty) empty (node (-57845142618662224) (node 0 empty (node 0 empty empty empty (node 0 empty
  empty empty empty (node 0 empty empty empty (tip 20618035224809) empty)) empty) (node 0 empty
  (node (-1836466844221550) empty empty (node 33263658048806 empty (node (-7289531158944) empty
  empty empty (tip 14579094243200) empty) empty (node (-68058307039926) empty (tip
  19269803310220) empty empty empty) empty) (node 0 empty (tip 84513883773476) empty empty
  empty) empty) empty (node 0 empty (node 0 empty empty empty (tip 116836142913446) empty) (tip
  87328110350146) empty empty) empty) (node 0 empty (node 0 empty empty empty empty (node 0
  empty (tip (-112495374299599)) empty empty empty)) empty empty (node 0 empty (node 0 empty
  empty empty empty (tip (-67007562196840))) empty (tip 109117722160937) empty)) empty) (node
  (-1836466844221550) (node 0 empty (node 0 empty empty (node 0 empty empty empty (tip
  (-18174691940692)) empty) empty empty) empty (node 0 empty empty empty empty (node 0 empty
  (tip (-112495374299599)) (tip (-67007562196840)) empty empty)) empty) empty (node 0 empty
  empty empty (node 0 empty empty (node 0 empty (tip (-14579094243200)) empty empty empty) empty
  empty) empty) (node 0 empty (node 0 empty empty (tip 68058307039926) empty empty) empty empty
  (node (-129735757385746) empty empty empty (node 117874737153488 empty (tip 84513883773476)
  (tip 116836142913446) empty empty) empty)) empty) empty (node 57845142618662224 empty (node 0
  empty empty empty (node 0 empty empty (node 0 empty empty empty (node 0 empty (tip
  19269799454744) empty empty empty) empty) empty (node 0 empty empty empty (node 0 empty (tip
  19269803310220) empty empty empty) empty)) empty) (node 0 empty (node (-3672933688443100)
  empty empty (node 0 empty (node 0 empty empty empty (tip 14579062317888) (tip 14579094243200))
  empty (node (-41803450262126) empty empty empty empty (tip 18174691940692)) (tip
  (-68058307039926))) empty empty) empty empty empty) empty empty) empty) empty empty) empty
  empty empty)

theorem r3_eq : Table.collect subtract rels3 = r3 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r4 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 (node 0 empty (node 0 (node 0 empty empty
  empty (node 0 empty empty (tip 18174620840397) empty (tip 18174702072399)) empty) empty (node
  90715454058559 (node 0 empty (tip 9634888101173) empty (tip 18174682886964) empty) (node
  (-86821710180452) empty empty empty (tip 14579077390158) empty) empty (node 222304127731734
  empty (tip 19269812329967) empty empty (tip (-2642063081268))) empty) (node 2371634641853260
  (node 0 empty (tip 19269780176135) (tip 18174600668683) empty (tip 18174688318767)) empty
  empty empty empty) empty) empty (node 0 empty empty (node 0 empty empty empty (tip
  (-14579077390158)) empty) empty empty) empty) (node 0 (node 0 empty (node 0 empty empty (tip
  (-90715454058559)) empty empty) empty empty empty) empty empty (node 0 empty (node 0 empty
  empty (tip (-181430918319821)) empty empty) (node 0 empty empty empty (node 0 empty (tip
  19269812329967) empty empty empty) empty) empty empty) empty) empty (node 0 (node 0 empty
  empty empty (node 0 empty empty (tip 245269323677517) empty empty) empty) (node 0 empty empty
  (node 0 empty (node 0 empty empty empty (tip 22965195945783) empty) empty empty empty) empty
  empty) (node (-2190203723533439) empty (node 0 empty empty (node 0 empty empty empty (tip
  18174620840397) empty) empty empty) empty empty (node 0 empty empty (node 0 empty empty empty
  (tip 18174702072399) empty) empty empty)) empty (node 0 empty empty (node 0 empty empty empty
  empty (node 0 empty empty empty (tip (-2642063081268)) empty)) empty empty)) empty) empty
  empty) empty (node 0 (node 0 empty (node 0 empty empty (node 0 (node 0 empty empty (node 0
  empty (tip 9634888101173) empty empty empty) empty empty) (tip 100350342159732) empty (node 0
  empty empty (node 0 empty (tip 19269780176135) empty empty empty) empty empty) empty) (node 0
  (node 0 empty empty empty (node 0 empty (tip 19269812329967) empty empty empty) empty) (tip
  200700698495956) empty empty empty) empty) (node 0 empty (node 0 (node 0 empty (node 0 empty
  empty (tip 43410855090226) (tip 14579077390158) empty) (node 0 empty empty empty (tip
  18174682886964) empty) (node 0 empty empty (tip 22965195945783) empty (tip (-2642063081268)))
  empty) empty (node 0 empty empty empty (node (-18174620840397) empty empty empty empty (tip
  18174702072399)) empty) (node 2190203723533439 empty empty (node (-199605518988504) empty (tip
  19269780176135) empty empty (tip 18174688318767)) empty empty) empty) empty empty empty) (node
  0 empty empty (node 0 empty (node 0 empty empty (node 0 empty empty empty (tip 18174600668683)
  empty) empty empty) empty (tip (-225999511347550)) (node 0 empty empty (node 0 empty empty
  empty (tip 18174688318767) empty) empty empty)) empty empty) empty) (node 0 (node 0 empty
  (node 0 empty empty empty (node 0 empty empty (tip (-18174620840397)) empty (tip
  (-18174702072399))) empty) (node 0 empty (node 0 empty empty empty (tip (-18174682886964))
  empty) empty (node 0 empty (tip (-22965195945783)) empty empty (tip 2642063081268)) empty)
  (node 0 empty (node 0 empty empty (tip (-18174600668683)) empty (tip (-18174688318767))) empty
  empty empty) empty) empty empty (node 0 empty empty (node 0 empty empty empty (node 0 empty
  (tip (-14579077390158)) empty empty empty) empty) empty empty) empty) empty (node 0 empty
  (node 0 empty empty (node 0 empty (node 0 empty empty empty (tip (-199605591004082)) empty)
  empty (node 0 empty empty (node 0 empty (tip 19269776202346) empty empty empty) empty empty)
  (node 0 empty empty (node 0 empty (tip 19269780176135) empty empty empty) empty empty)) (node
  0 empty empty (tip (-245269323677517)) empty empty) (node 0 empty (node 0 empty empty empty
  (tip (-199605606638588)) empty) empty (node 0 empty empty empty empty (node 0 empty (tip
  19269812329967) empty empty empty)) empty)) (node 0 empty (node (-2190203723533439) empty
  empty (node 0 empty empty empty empty (node (-18174702072399) empty empty empty (tip
  18174620840397) empty)) (node 0 empty (node 0 empty empty (tip 86821710180452) empty (tip
  14579077390158)) (node 0 empty empty empty empty (tip 18174682886964)) empty (node
  247911386758785 empty empty (tip 22965195945783) empty empty)) (node 2190203723533439 empty
  empty (node 0 empty empty empty (tip 18174600668683) empty) empty empty)) empty empty empty)
  empty empty) empty) empty empty) empty empty empty)

theorem r4_eq : Table.collect subtract rels4 = r4 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r5 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 (node 0 empty (node 0 empty empty empty
  (node 0 empty (node (-173643467205036) empty empty (tip 14579021597499) empty (tip
  14579071365453)) (node 44546370498833 empty (tip 19269806670784) empty empty (tip
  (-2642067224996))) empty (node 237884891099401 empty (tip 19269809675818) (tip
  (-2642023229552)) empty empty)) empty) (node 0 (node 0 empty (tip 303793501432734) empty (node
  (-44429382287783) empty (tip 85536687974090) empty empty empty) empty) (node 267944376910681
  empty empty empty (tip 71408709431974) empty) empty empty empty) (node 0 empty (node 0 empty
  empty empty (tip (-14579021597499)) empty) empty empty (node 0 empty empty empty (tip
  (-14579071365453)) empty)) empty) (node 0 empty empty (node 0 empty (tip 267944376910681)
  empty empty empty) (node 0 (node 0 empty empty empty (node 0 empty (tip 19269806670784) empty
  empty empty) empty) empty empty empty (node 0 empty empty empty (node 0 empty (tip
  19269809675818) empty empty empty) empty)) empty) empty (node 0 empty (node 0 (node 0 empty
  (node 0 empty empty empty (tip 22965193966974) empty) empty empty empty) empty empty (node 0
  empty (node 0 empty empty (tip (-71408709431974)) empty empty) (tip 67511564465807) empty
  empty) (node 0 empty (node 0 empty empty empty (tip 22965241377753) empty) empty empty empty))
  (node 0 empty empty empty (node 0 empty empty (node 0 empty (tip 85536687974090) empty empty
  empty) empty empty) empty) empty (node 0 (node 0 empty empty empty empty (node 0 empty empty
  empty (tip (-2642067224996)) empty)) (node 0 empty empty empty empty (node 0 empty empty empty
  (tip (-2642023229552)) empty)) empty (node 0 empty empty (tip 260850132477154) empty empty)
  empty)) empty) empty empty) empty (node 0 (node 0 empty (node 0 (node 0 empty (node 0 empty
  empty (tip (-267944376910681)) empty empty) empty empty empty) empty empty (node 0 empty empty
  (node 0 empty empty empty (node 0 empty (tip 19269806670784) empty empty empty) empty) empty
  (node 0 empty empty empty (node 0 empty (tip 19269809675818) empty empty empty) empty)) empty)
  (node 0 (node 0 empty (node 0 empty empty empty (node 0 empty empty (tip (-71408709431974))
  empty empty) empty) (node 0 empty (tip 303793501432734) empty (node (-44429382287783) empty
  (tip 85536687974090) empty empty empty) empty) empty empty) (node 0 empty empty empty (node
  (-67511564465807) empty (node (-14579021597499) empty empty (tip 173643467205036) empty (tip
  14579071365453)) empty empty (node 263492155706706 empty (tip 19269809675818) (tip
  22965241377753) empty empty)) empty) empty (node 0 empty (node 0 empty empty empty (node 0
  empty empty (tip 14579021597499) empty empty) empty) empty empty (node 0 empty empty empty
  (node 0 empty empty (tip 14579071365453) empty empty) empty)) empty) (node 0 empty (node 0
  empty empty (node 0 empty (node 0 empty empty empty (tip 22965193966974) empty) empty empty
  empty) (node (-48241757795023) empty (tip 71408709431974) empty empty empty) (node 0 empty
  (node 0 empty empty empty (tip 22965241377753) empty) empty empty empty)) empty empty (node 0
  empty (node 0 empty empty empty empty (node 0 empty empty empty (tip (-2642023229552)) empty))
  (node 0 empty empty empty empty (node 0 empty empty empty (tip (-2642067224996)) empty)) (tip
  (-241580322801336)) empty)) empty) (node 0 (node 0 empty empty empty (node 0 empty empty (node
  0 empty (tip (-22965193966974)) empty empty (tip 2642067224996)) empty (node 0 empty (tip
  (-22965241377753)) (tip 2642023229552) empty empty)) empty) empty (node 0 empty (node
  303793501432734 empty empty empty (tip 174395452549656) empty) empty empty empty) (node 0
  empty empty empty empty (node 0 empty empty empty (node 0 empty (tip (-14579071365453)) empty
  empty empty) empty)) empty) empty (node 0 empty (node 0 empty empty empty (node 0 empty (node
  0 empty empty (tip (-535888753821362)) empty empty) empty empty empty) (node 0 empty empty
  (node 0 empty empty empty empty (node 0 empty (tip 19269806670784) empty empty empty)) empty
  empty)) (node 0 empty (node 0 empty empty empty empty (node (-260850132477154) empty (node 0
  empty empty (tip 86821733602518) (tip 14579021597499) empty) empty (node 70153631690803 empty
  empty (tip 22965193966974) empty empty) empty)) empty (node 0 empty (node 0 empty empty empty
  empty (node 0 empty empty (tip (-71408709431974)) empty empty)) (node 0 empty (tip
  607587002865468) empty empty (node (-44429382287783) empty (tip 85536687974090) empty empty
  empty)) empty empty) empty) empty empty) empty) empty empty) empty empty empty)

theorem r5_eq : Table.collect subtract rels5 = r5 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r6 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 (node 0 empty empty (node 0 empty (node 0
  empty empty empty (node 287968977728516 empty empty empty empty (tip 15016629794273)) empty)
  empty (node 1815855852215969 (node 0 empty (tip 85536694223746) empty empty empty) (node
  446429354275589 empty empty empty empty (tip 15016616889728)) empty empty (node
  385100273429968 empty (tip 103678055879360) empty empty empty)) empty) (node 4359008115026542
  (node 0 empty (tip 607587064576140) (node 0 empty (tip 85536649125459) empty empty empty)
  empty (node (-44429409944188) empty (tip 85536613953801) empty empty empty)) empty empty empty
  empty) empty) (node 0 empty empty (node 0 empty (node 0 empty empty empty (tip
  (-527324150214893)) empty) empty empty empty) empty empty) empty (node 0 empty (node 0 empty
  empty empty (node 0 empty (node 71408759032284 empty empty empty empty (tip
  (-107159074370573))) empty empty empty) empty) (node 0 (node 0 empty empty (node 0 empty (tip
  85536649125459) empty empty empty) empty empty) empty empty (node (-287968977728516) empty
  (tip 375020595243305) empty empty (tip 277941199059395)) (node 0 empty empty (node 0 empty
  (tip 85536613953801) empty empty empty) empty empty)) empty (node 0 empty empty empty (node 0
  empty empty empty empty (node (-15016616889728) empty (tip 103678055879360) (tip
  15016629794273) empty empty)) empty)) empty) empty empty) empty (node 0 (node 0 empty (node 0
  (node 0 empty (node 0 empty empty empty (tip (-527324150214893)) empty) empty empty empty)
  empty empty empty empty) (node 0 (node 0 empty (node 0 empty empty empty (node 287968977728516
  empty empty empty empty (tip 15016629794273)) empty) empty (node 0 empty (node 375020595243305
  empty empty (tip (-71408759032284)) empty (tip 15016616889728)) (node 0 empty (tip
  85536694223746) empty empty empty) empty (node 277941199059395 empty (tip 103678055879360)
  (tip (-107159074370573)) empty empty)) empty) empty empty (node 4359008115026542 empty empty
  (node 0 empty (tip 1215174129152280) empty empty (node (-88858819888376) empty (tip
  85536613953801) empty empty empty)) empty empty) empty) (node 0 empty (node 0 empty empty
  empty (node 0 empty (node 0 empty empty (tip (-71408759032284)) empty (tip
  (-107159074370573))) empty empty empty) empty) (node 0 empty empty empty (node 0 empty empty
  (node 0 empty (tip 85536694223746) empty empty empty) empty empty) empty) empty (node 0 empty
  empty empty (node 0 empty empty empty empty (node (-15016629794273) empty (tip
  103678055879360) (tip 15016616889728) empty empty)) empty)) empty) (node 0 empty empty (node 0
  empty empty empty (node (-913511106757771) empty (tip 612860844438639) empty empty (node
  (-174263143180035) empty (tip 107159074370573) empty empty empty)) empty) (node
  (-8718016230053084) empty (node 607587064576140 empty empty (tip 85536649125459) empty (tip
  174395433842177)) empty empty empty) empty) empty (node 0 (node 0 empty empty empty (node 0
  empty empty (node 0 empty empty empty (node 0 empty (tip 85536649125459) empty empty empty)
  empty) empty (node 0 empty empty empty (node 0 empty (tip 85536613953801) empty empty empty)
  empty)) empty) (node 0 empty empty empty (node 0 empty (node 0 empty empty empty empty (tip
  (-527324150214893))) empty empty empty) empty) (node 0 empty empty empty (node 0 empty (node
  (-287968977728516) empty empty empty empty (tip 272952347934243)) empty empty (node
  366324651941143 empty (node 360003978353577 empty empty (tip (-71408759032284)) empty empty)
  (node 0 empty (tip 85536694223746) empty empty empty) empty empty)) (node 4359008115026542
  empty empty (node 0 empty (tip 607587064576140) empty (node 0 empty (tip 85536649125459) empty
  empty empty) empty) empty empty)) empty empty) empty) empty empty) empty empty empty)

theorem r6_eq : Table.collect subtract rels6 = r6 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r7 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 (node 0 empty empty empty (node 0 empty
  (node (-770305705791513) empty empty (node 181619911359943 empty empty empty empty (tip
  15016649321909)) empty (node 374958537799328 empty empty (tip 15016622966817) empty empty))
  (node 725598014354548 (node 0 empty (tip 85536654869177) empty empty empty) (node
  446429478577704 empty empty empty empty (tip 15016632315573)) empty empty (tip
  385100135496282)) empty empty) empty) (node 0 (node 0 empty (node 0 empty empty empty (tip
  (-527324115089285)) empty) empty empty empty) empty (node 0 empty empty empty (tip
  198273899265263) empty) (node 0 empty (tip 535888751127431) empty empty empty) empty) empty
  (node 0 (node 0 empty empty empty (node 0 empty (tip 375020682079503) empty empty (tip
  277941202405896)) empty) (node 0 (node 0 empty (node 0 empty empty (tip (-71408742313856))
  empty empty) empty empty empty) empty (node 0 empty (node 71408796498201 empty empty empty
  empty (tip (-107158933090386))) empty empty empty) (tip (-110211169046087)) (node 0 empty
  (node 0 empty empty (tip (-71408784657866)) empty empty) empty empty empty)) (node 0 empty
  (tip (-1306194456918944)) empty empty empty) empty (node 0 (node 0 empty empty empty empty
  (node 0 empty empty (tip 15016649321909) empty empty)) (node 0 empty empty empty empty (node 0
  empty empty (tip 15016622966817) empty empty)) (node 0 empty empty empty empty (tip
  (-15016632315573))) (tip (-303549753141462)) empty)) empty) empty empty) empty (node 0 (node 0
  empty (node 0 empty empty (node 0 empty (node 0 empty empty empty (tip (-527324115089285))
  empty) empty empty empty) (node 0 empty (node 0 empty empty (tip (-535888751127431)) empty
  empty) empty empty empty) empty) (node 0 empty empty empty (node (-198273899265263) (node 0
  empty (node 0 empty empty (tip (-71408796498201)) empty (tip 15016632315573)) (node 0 empty
  (tip 85536654869177) empty empty empty) empty (node 0 empty empty (tip (-107158933090386))
  empty empty)) (node (-1416405625965031) empty empty (tip (-535888751127431)) empty (node
  288533130174645 empty empty (tip (-71408784657866)) empty empty)) empty empty empty) empty)
  (node 0 empty (node 0 empty empty (node 0 empty (tip 71408742313856) empty empty empty) (node
  0 empty empty (tip 110211169046087) empty empty) (node 0 empty (tip 71408784657866) empty
  empty empty)) (node 0 empty empty empty (node 0 empty (tip 375020682079503) empty empty (tip
  277941202405896)) empty) empty (node 0 empty (node 0 empty empty empty empty (tip
  (-15016622966817))) (node 0 empty empty empty empty (tip (-15016649321909))) (node 0 empty
  empty (tip 303549753141462) empty empty) empty)) empty) (node 0 empty empty empty (node
  (-1306194456918944) empty empty (node 176746782814240 empty (tip 612860769958462) empty empty
  (node (-277941202405896) empty (tip 107158933090386) empty empty empty)) empty empty) empty)
  empty (node 0 (node 0 empty (node 0 empty empty (node 0 empty (node 0 empty empty empty (tip
  (-71408742313856)) empty) empty empty empty) (node 0 empty (node 0 empty empty (tip
  (-71408796498201)) empty (tip (-107158933090386))) empty empty empty) (node 0 empty (node 0
  empty empty empty (tip (-71408784657866)) empty) empty empty empty)) (node 0 empty empty empty
  (node 0 empty empty (node 0 empty (tip 85536654869177) empty empty empty) empty empty) empty)
  empty (node 0 empty (node 0 empty empty empty empty (node 0 empty empty empty (tip
  15016622966817) empty)) (node 0 empty empty empty empty (node 0 empty empty empty (tip
  15016649321909) empty)) (node 0 empty empty empty empty (node 0 empty empty (tip
  15016632315573) empty empty)) empty)) (node 0 empty empty (node 0 empty (node 0 empty empty
  empty empty (tip (-527324115089285))) empty empty empty) (node 0 empty empty empty empty (tip
  (-79667303140633))) (node 0 empty (node 0 empty empty (tip (-535888751127431)) empty empty)
  empty empty empty)) (node 0 empty empty empty empty (node 0 empty (node (-1609744210060406)
  empty empty empty (node 95194519724178 empty empty (tip (-71408742313856)) empty empty) empty)
  empty (node 0 empty (node 360004049763930 empty empty (tip (-71408796498201)) empty empty)
  (node 0 empty (tip 85536654869177) empty empty empty) empty empty) empty)) empty empty) empty)
  empty empty) empty empty empty)

theorem r7_eq : Table.collect subtract rels7 = r7 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r8 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 (node 0 empty empty empty (node 0 empty
  empty (node 0 empty empty empty empty (node 0 empty (tip 103678116830307) empty empty empty))
  empty (node 2741561696744720 (node 0 empty (tip 85536622668772) empty empty empty) (node
  450984205110546 empty empty (tip 15016610210957) empty empty) (node 173873542349945 empty (tip
  103678106947424) empty empty empty) empty empty)) empty) (node (-18351598629156632) (node 0
  empty (node 0 empty empty (node 0 empty empty empty (tip (-11361302086159)) empty) (node 0
  empty empty (tip (-11361288220545)) empty (tip (-11361305573228))) empty) (node 0 empty (tip
  (-62994354047236)) empty empty empty) empty empty) empty empty (node 0 empty (node 0 empty
  empty empty empty (tip (-527324125681924))) empty empty empty) empty) empty (node 0 empty
  (node 0 (node 0 empty (node 0 empty empty empty empty (tip (-107158935081934))) empty empty
  empty) empty empty (node 0 empty empty empty empty (tip 66714607268011)) (node 0 empty (tip
  71408833840296) empty empty empty)) (node 0 (node 0 empty empty empty (node 0 empty empty (tip
  (-11361302086159)) empty empty) empty) (node 0 empty empty empty (node 0 empty empty (tip
  (-11361288220545)) empty empty) empty) empty empty (node 2214237571062796 empty empty empty
  (node 0 empty empty (tip (-11361305573228)) empty empty) empty)) empty (node 0 (node 0 empty
  empty empty empty (node 0 empty (tip 103678106947424) empty empty empty)) (node 0 empty empty
  empty empty (tip (-15016610210957))) (node 0 empty empty empty empty (node 0 empty (tip
  103678116830307) empty empty empty)) (node 0 empty (tip 379575371270250) empty empty empty)
  empty)) empty) empty empty) empty (node (-8049634510094446) (node 0 empty (node 0 (node 0
  empty empty (node 0 empty empty empty (tip 11361302086159) empty) (node 0 empty empty (tip
  11361288220545) empty (tip 11361305573228)) empty) empty (node 1094667627460252 empty (node 0
  empty empty empty (node 11361288220545 empty empty empty empty (tip (-11361305573228))) empty)
  empty empty empty) (node 0 empty (node 0 empty empty empty empty (tip (-527324125681924)))
  empty empty empty) empty) (node 0 empty empty empty (node 0 (node 0 empty empty empty empty
  (node 0 empty (tip 103678116830307) empty empty empty)) empty empty empty (node
  2147522963794785 empty (node 364558761059293 empty empty (tip (-71408833840296)) empty empty)
  (node (-527324125681924) empty (tip 85536622668772) empty empty empty) empty empty)) empty)
  (node 0 empty (node 0 empty empty (node 0 empty (node 0 empty empty empty empty (tip
  (-107158935081934))) empty empty empty) (node 0 empty empty empty empty (tip 66714607268011))
  (node 0 empty (node 0 empty empty (tip (-71408833840296)) empty empty) empty empty empty))
  (node 0 empty empty empty empty (node 0 empty empty (node 0 empty (tip 85536622668772) empty
  empty empty) empty empty)) empty (node 0 empty (node 0 empty empty empty empty (node 0 empty
  empty (tip 15016610210957) empty empty)) (node 0 empty empty empty empty (node 0 empty (tip
  103678106947424) empty empty empty)) (node 0 empty (tip 379575371270250) empty empty empty)
  empty)) empty) (node 0 empty empty empty (node 0 empty empty (node 0 empty empty empty empty
  (tip 103678116830307)) empty (node (-1834662199792546) empty (tip 612860748350696) (node
  36963499679413 empty (tip 107158935081934) empty empty empty) empty empty)) empty) empty (node
  0 (node 0 empty (node 0 empty empty (node 0 empty (node 0 empty empty empty empty (tip
  (-107158935081934))) empty empty empty) empty (node 0 empty (node 0 empty empty (tip
  (-71408833840296)) empty empty) empty empty empty)) (node 0 empty empty empty empty (node 0
  empty empty (node 0 empty (tip 85536622668772) empty empty empty) empty empty)) empty (node 0
  empty (node 0 empty empty empty empty (node 0 empty empty (tip 15016610210957) empty empty))
  (node 0 empty empty empty empty (node 0 empty (tip 103678106947424) empty empty empty)) (node
  0 empty empty empty empty (node 0 empty (tip 103678116830307) empty empty empty)) empty))
  (node (-16099269020188892) empty empty (node 2252329608967740 empty (node 0 empty empty empty
  (node 11361302086159 empty empty empty empty (tip (-11361302086159))) (node 11361305573228
  empty empty empty (tip (-11361288220545)) empty)) empty (node 0 empty (tip (-62994354047236))
  empty empty empty) empty) empty empty) (node 0 empty empty empty empty (tip
  (-2214237571062796))) empty empty) empty) empty empty) empty empty empty)

theorem r8_eq : Table.collect subtract rels8 = r8 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r9 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 0 (node 0 empty empty (node 0
  empty (node 0 empty empty empty (tip (-11361249204269)) empty) empty (node (-130439133732927)
  empty (tip (-16952269801235)) empty empty (tip (-3551384767025))) empty) (node
  1157071070883833 empty (node (-125988649969585) empty empty (tip (-11361242800545)) empty (tip
  (-11361255285120))) (node (-126759272851322) empty (tip (-16952270235476)) empty empty (tip
  (-3551383577822))) empty (node (-172127885634497) empty (tip (-16952283339826)) (tip
  (-3551381345421)) empty empty)) empty) empty (node 0 (node 0 empty (node (-31497142196408)
  empty empty empty (tip (-11361253533510)) empty) empty empty empty) empty empty empty empty)
  (node 0 empty empty (node 0 empty (tip (-125988649969585)) empty empty empty) empty empty)
  empty) empty (node 0 (node 0 empty (node 0 empty empty empty (tip 11361242800545) empty) (node
  0 empty empty empty (tip (-119077884528658)) empty) (node 0 empty empty (tip 11361253533510)
  empty empty) (node 0 empty empty empty (tip 11361255285120) empty)) (node 0 (node 0 empty
  empty empty (node 0 empty (tip (-16952270235476)) empty empty empty) empty) empty (node 0
  empty empty empty (node (-126759272851322) empty (tip (-16952269801235)) empty empty empty)
  empty) empty (node 0 empty empty empty (node 0 empty (tip (-16952283339826)) empty empty
  empty) empty)) empty empty (node 0 (node 0 empty empty empty (node 0 empty empty empty empty
  (tip (-3551383577822))) empty) (node 0 empty empty empty (node 0 empty empty empty empty (tip
  (-3551381345421))) empty) (node 0 empty empty empty (node (-172127885634497) empty empty empty
  empty (tip (-3551384767025))) empty) empty empty)) empty) empty empty) empty (node 0 (node 0
  empty (node 0 (node 0 empty empty (node 0 empty (node (-31497142196408) empty empty empty (tip
  (-11361253533510)) empty) empty empty empty) empty empty) empty (node 0 (node 0 empty (node 0
  empty empty empty (tip (-11361249204269)) empty) empty (node 0 empty (tip (-16952269801235))
  empty empty (tip (-3551384767025))) empty) empty empty (node 1397317207666847 empty (node
  (-114627407169040) empty empty empty empty (tip (-11361255285120))) empty empty (node
  (-165025119522051) empty (tip (-16952283339826)) empty empty empty)) empty) (node
  (-1283059720853418) empty empty (node 109807002615846 empty empty empty empty (tip
  3551383577822)) empty (node 155175602294671 empty empty (tip 3551381345421) empty empty))
  empty) (node 0 empty (tip (-31497142196408)) empty empty empty) (node 0 empty (node 0 empty
  empty (node 0 empty empty empty (node 0 empty (tip (-16952270235476)) empty empty empty)
  empty) empty (node 0 empty empty empty (node 0 empty (tip (-16952283339826)) empty empty
  empty) empty)) (node 0 empty (node 0 empty empty empty (node 0 empty empty (tip
  (-11361242800545)) empty empty) empty) empty empty (node 0 empty empty empty (node 0 empty
  empty (tip (-11361255285120)) empty empty) empty)) empty (node 0 empty (node 0 empty empty
  empty (node 0 empty empty empty empty (tip (-3551381345421))) empty) (node 0 empty empty empty
  (node 0 empty empty empty empty (tip (-3551383577822))) empty) empty empty)) empty) empty
  empty (node 0 empty (node 0 empty empty (node (-1157071070883833) empty empty empty (node
  130439133732927 empty (node 11361249204269 empty empty empty empty (tip (-11361249204269)))
  empty empty (node (-126887748965902) empty (tip (-16952269801235)) empty empty empty)) (node
  1329198956518330 empty (node (-114627394684465) empty empty empty (tip (-11361242800545))
  empty) empty (node (-123207889273500) empty (tip (-16952270235476)) empty empty empty) empty))
  (node 0 empty empty (node 0 empty (node (-51633030859306) empty empty empty empty (tip
  (-11361253533510))) empty empty empty) empty empty) empty) empty empty empty) empty) empty
  empty) empty empty empty)

theorem r9_eq : Table.collect subtract rels9 = r9 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r10 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 0 empty empty (node 0 (node 0
  empty empty empty (node (-130439153991319) empty (tip (-16952246847155)) empty empty (tip
  (-3551384907918))) empty) (node 0 (node 0 empty empty empty (tip (-11361301777187)) empty)
  empty empty (node 11361300764684 empty empty empty empty (tip (-11361310379921))) empty) empty
  (node 201694690706973 (node 0 empty (tip (-16952247251390)) empty empty (tip
  (-3551381583870))) (node (-114627323940466) empty empty empty empty (tip (-11361253756304)))
  empty empty (node (-101782638680367) empty (tip (-16952241603162)) empty empty empty)) empty)
  (tip (-414386996555901)) empty) empty (node 0 (node 0 empty empty empty (node 0 empty (tip
  11361255615916) empty empty (tip 11361253756304)) empty) (node 0 empty empty (tip
  414386996555901) (node 0 empty empty (node 0 empty (tip (-16952246847155)) empty empty empty)
  empty (node 0 empty (tip (-16952241603162)) empty empty empty)) empty) (node 0 empty (node 0
  empty empty empty (tip (-201694690706973)) empty) empty (node 0 empty (node 0 empty empty (tip
  (-11361300764684)) empty empty) empty empty (node 0 empty empty (tip (-11361310379921)) empty
  empty)) (node 0 empty empty empty (tip (-105334029439649)) empty)) empty (node 0 empty empty
  empty (node 0 empty (node 0 empty empty empty empty (tip (-3551390759282))) (node 0 empty
  empty empty empty (tip (-3551384907918))) empty empty) empty)) empty) empty empty) empty (node
  0 (node 0 empty (node 0 (node 0 empty (node 0 empty empty (node 0 empty empty empty (tip
  (-11361301777187)) empty) (node 0 empty empty (tip (-11361300764684)) empty (tip
  (-11361310379921))) empty) (node 0 empty empty empty (node (-130439153991319) empty (tip
  (-16952246847155)) empty empty (tip (-3551384907918))) empty) (node 0 empty (node
  (-62994289778191) empty empty (tip (-11361255615916)) empty (tip (-11361253756304))) (node
  (-201694690706973) empty (tip (-16952247251390)) empty empty (tip (-3551381583870))) empty
  (node (-105334029439649) empty (tip (-16952241603162)) (tip (-3551390759282)) empty empty))
  empty) empty empty (node 0 empty empty (tip 414386996555901) empty empty) empty) (node 0 (node
  0 empty (node 0 empty empty empty (tip 11361301777187) empty) empty (node 0 empty (tip
  11361300764684) empty empty (tip 11361310379921)) empty) (node 0 empty empty empty (node
  113486907144164 empty empty empty empty (tip 3551384907918)) empty) empty (node
  (-62994289778191) empty (node 184742443455583 empty empty empty empty (tip 3551381583870))
  empty empty (node 88381787836487 empty (tip 3551390759282) empty empty empty)) empty) (node 0
  empty (node (-414386996555901) empty empty empty (node 0 empty empty (node 0 empty (tip
  (-16952247251390)) empty empty empty) empty (node 0 empty (tip (-16952241603162)) empty empty
  empty)) empty) (node 0 empty empty empty (node 0 empty (node 0 empty empty (tip
  (-11361255615916)) empty empty) empty empty (node 0 empty empty (tip (-11361253756304)) empty
  empty)) empty) empty (node 0 empty empty empty (node 0 empty (node 0 empty empty empty empty
  (tip (-3551390759282))) (node 0 empty empty empty empty (tip (-3551381583870))) empty empty)
  empty)) empty) empty empty (node 0 empty (node 0 empty empty empty (node 0 empty (node 0 empty
  empty (node 11361301777187 empty empty empty empty (tip (-11361301777187))) empty (node
  11361310379921 empty empty (tip (-11361300764684)) empty empty)) (node 130439153991319 empty
  empty empty empty (node (-126887769083401) empty (tip (-16952246847155)) empty empty empty))
  empty (node 105334029439649 empty (node (-51633036021887) empty empty (tip (-11361255615916))
  empty empty) (node (-198143309123103) empty (tip (-16952247251390)) empty empty empty) empty
  empty)) (node 0 empty empty (tip 414386996555901) empty empty)) empty empty empty) empty)
  empty empty) empty empty empty)

theorem r10_eq : Table.collect subtract rels10 = r10 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r11 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 0 empty empty empty (node
  7856939553264628 (node 0 empty (node (-62994289594473) empty empty (tip (-11361254145464))
  empty (tip (-11361253330674))) (node (-126759277042242) empty (tip (-16952254747890)) empty
  empty (tip (-3551375900957))) empty (node (-172127855277346) empty (tip (-16952252430504))
  (tip (-3551385352431)) empty empty)) (node 0 (node 0 empty empty (tip (-11361307447432)) empty
  (tip (-11361300475011))) empty (node 11361299911008 empty empty empty empty (tip
  (-11361301635849))) empty (node 11361296207671 empty empty (tip (-11361300031624)) empty
  empty)) empty empty empty) empty) empty (node (-7856939553264628) (node 0 empty (node 0 empty
  empty (tip 11361254145464) empty empty) empty empty (node 0 empty empty (tip 11361253330674)
  empty empty)) (node 0 (node 0 empty empty (node 0 empty (tip (-16952254747890)) empty empty
  empty) empty empty) empty empty empty (node 0 empty empty (node 0 empty (tip
  (-16952252430504)) empty empty empty) empty empty)) (node 0 (node 0 empty (node 0 empty empty
  (tip (-11361299911008)) empty empty) empty empty (node 0 empty empty (tip (-11361301635849))
  empty empty)) (node 0 empty empty empty empty (node 0 empty empty (tip (-11361300031624))
  empty empty)) empty empty (node 0 empty (node 0 empty empty (tip (-11361296207671)) empty
  empty) empty empty empty)) empty (node 0 (node 0 empty empty (node 0 empty empty empty empty
  (tip (-3551375900957))) empty empty) (node 0 empty empty (node 0 empty empty empty empty (tip
  (-3551385352431))) empty empty) empty empty empty)) empty) empty empty) empty (node 0 (node 0
  empty (node 0 empty empty empty (node 7856939553264628 empty (node 0 empty empty (node
  11361307447432 empty empty empty empty (tip (-11361300475011))) empty (node 11361300031624
  empty empty (tip (-11361296207671)) empty empty)) (node 126759277042242 empty (node
  (-114627325043482) empty empty empty empty (tip (-11361253330674))) empty empty (node
  (-168576469924915) empty (tip (-16952252430504)) empty empty empty)) empty empty) empty) empty
  (node 0 (node 0 empty (node 0 empty empty (tip 11361307447432) empty (tip 22722600506635))
  (node 0 empty (tip 11361299911008) empty empty (tip 11361301635849)) empty (node 0 empty (tip
  11361296207671) empty empty empty)) (node (-62994289594473) empty empty (node 109807022294352
  empty empty empty (tip (-126759277042242)) (tip 3551375900957)) empty (node 155175602846842
  empty empty (tip 3551385352431) empty empty)) empty empty (node 0 empty empty (node 0 empty
  empty empty (tip (-172127855277346)) empty) empty empty)) empty) empty empty (node 0 (node 0
  empty (node 0 empty empty (node 0 empty empty empty (node 0 empty (tip (-16952254747890))
  empty empty empty) empty) empty (node 0 empty empty empty (node 0 empty (tip
  (-16952252430504)) empty empty empty) empty)) (node 0 empty (node 0 empty empty empty (node 0
  empty empty (tip (-11361254145464)) empty empty) empty) empty empty (node 0 empty empty empty
  (node 0 empty empty (tip (-11361253330674)) empty empty) empty)) (node 0 empty (node 0 empty
  empty (node 0 empty empty empty (tip (-11361307447432)) empty) empty (node 0 empty empty empty
  (tip (-11361300031624)) empty)) (node 0 empty (node 0 empty empty empty (tip
  (-11361299911008)) empty) empty empty (node 0 empty empty empty (tip (-11361301635849))
  empty)) empty (node 0 empty (node 0 empty empty empty (tip (-11361296207671)) empty) (node 0
  empty empty empty (tip (-11361300475011)) empty) empty empty)) (node 0 empty (node 0 empty
  empty empty (node 0 empty empty empty empty (tip (-3551385352431))) empty) (node 0 empty empty
  empty (node 0 empty empty empty empty (tip (-3551375900957))) empty) empty empty)) (node
  (-7856939553264628) empty empty empty empty (node 7856939553264628 empty (node 0 empty empty
  (node 11361300475011 empty empty empty (tip (-11361307447432)) empty) (node 11361301635849
  empty empty (tip (-11361299911008)) empty empty) empty) (node 172127855277346 empty (node
  (-51633036263799) empty empty empty (tip (-11361254145464)) empty) empty (node
  (-123207901141285) empty (tip (-16952254747890)) empty empty empty) empty) empty empty)) empty
  empty empty) empty) empty empty) empty empty empty)

theorem r11_eq : Table.collect subtract rels11 = r11 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r12 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 0 empty empty empty (node 0
  empty empty (node 73038673429204 (node 0 empty (tip (-16952255206480)) empty empty (tip
  (-3551378355823))) (node 11361253073124 empty empty empty empty (tip (-11361241494086))) empty
  empty (node (-101782618442020) empty (tip (-16952250948866)) empty empty empty)) empty (node
  1253327837793102 (node 0 empty (tip (-16952250080496)) (tip (-3551379431873)) empty empty)
  (node (-114627368900037) empty empty (tip (-11361240581931)) empty empty) empty empty empty))
  empty) empty (node 0 (node 0 empty (node 0 empty empty empty (tip (-201694670269984)) (tip
  11361240581931)) (node 0 empty (tip 11361253073124) empty empty (tip 11361241494086)) empty
  (node 0 empty (tip 11361242700485) empty (tip (-105334003810286)) empty)) (node 0 empty empty
  (node 0 empty empty empty empty (node 0 empty (tip (-16952250948866)) empty empty empty))
  empty empty) empty empty (node 0 empty (node 0 empty empty empty (tip (-260306272530809))
  empty) (node 993021565262293 empty (node 0 empty empty empty empty (tip (-3551385368266)))
  empty empty empty) empty empty)) empty) empty empty) empty (node 0 (node 0 empty (node 0 empty
  empty empty (node 128655996840780 (node 0 empty (node 0 empty empty (tip (-11361253073124))
  empty (tip (-11361241494086))) (node 0 empty (tip (-16952255206480)) empty empty (tip
  (-3551378355823))) empty (node 0 empty (tip (-16952250948866)) (tip (-3551385368266)) empty
  empty)) empty empty empty (node 993021565262293 empty (node (-114627371018591) empty empty
  (tip (-11361242700485)) empty empty) (node (-256754893098936) empty (tip (-16952250080496))
  empty empty empty) empty empty)) empty) empty (node 0 empty (node 0 empty empty empty empty
  (node 0 empty empty (node 0 empty (tip (-16952250080496)) empty empty empty) empty empty))
  (node 0 empty (node 184742415063504 empty empty empty (tip (-201694670269984)) (node
  3551378355823 empty empty (tip (-11361240581931)) empty empty)) empty empty (node
  88381752861420 empty (node 3551385368266 empty empty (tip (-11361242700485)) empty empty)
  empty (tip (-105334003810286)) empty)) empty (node (-1056015871062554) empty (node
  243354022450313 empty empty (node 3551379431873 empty empty empty empty (tip
  (-3551379431873))) (tip (-260306272530809)) empty) empty empty empty)) empty) empty empty
  (node 0 (node 0 empty (node 0 empty empty empty (node 0 empty empty (node 0 empty (tip
  (-16952255206480)) empty empty empty) empty (node 0 empty (tip (-16952250948866)) empty empty
  empty)) (node 0 empty empty (node 0 empty (tip (-16952250080496)) empty empty empty) empty
  empty)) (node 0 empty (node 0 empty empty empty empty (node 0 empty empty (tip
  (-11361240581931)) empty empty)) empty (node 0 empty (node 0 empty empty (tip
  (-11361253073124)) empty empty) empty empty (node 0 empty empty (tip (-11361241494086)) empty
  empty)) (node 0 empty (node 0 empty empty (tip (-11361242700485)) empty empty) empty empty
  empty)) empty (node 0 empty (node 0 empty empty (node 0 empty empty empty empty (tip
  (-3551379431873))) empty empty) empty (node 0 empty (node 0 empty empty empty empty (tip
  (-3551385368266))) (node 0 empty empty empty empty (tip (-3551378355823))) empty empty)
  empty)) (node 0 empty empty (node 0 empty empty empty empty (node 0 empty (tip 11361241494086)
  empty empty empty)) empty (node (-993021565262293) empty empty empty (node 41006005389896
  empty (node 0 empty empty (tip (-11361253073124)) empty empty) (node (-198143291914161) empty
  (tip (-16952255206480)) empty empty empty) empty empty) empty)) empty empty empty) empty)
  empty empty) empty empty empty)

theorem r12_eq : Table.collect subtract rels12 = r12 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r13 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty (node 0 empty empty empty (node 0
  empty empty empty empty (node 0 empty empty (node (-105384597620629) empty (tip
  (-16952250419003)) empty empty empty) empty empty)) empty) empty (node 37146543245204648 (node
  0 empty (node (-1681235536359173) empty empty (node 294194695336564 empty empty empty empty
  (tip 33824514218452)) (node 0 empty empty empty empty (tip 38987458048237)) (node
  567151482386800 empty empty (tip 24517544624004) empty empty)) (node 0 empty (node
  (-415961872596822) empty empty empty empty (tip 33824531048710)) empty (node 0 empty empty
  empty empty (tip 55271890234764)) (node 597761641322844 empty (tip (-4433820031891)) empty
  (tip (-7057498576747)) empty)) empty (node 0 empty empty empty (node 0 empty empty (tip
  38987458048237) empty empty) empty)) (node 0 (node 0 empty empty empty empty (node 0 empty
  (tip (-16952250419003)) empty empty empty)) empty (node (-294194695336564) empty empty empty
  (node 0 empty empty empty empty (tip (-7057498576747))) empty) empty (node 0 empty empty empty
  (tip (-108935985131792)) empty)) empty empty (node 0 (node 0 empty (node 0 empty empty empty
  empty (tip (-3551387511163))) empty (node 0 empty empty (tip 33824514218452) empty empty)
  empty) (node 0 empty empty empty (node 0 empty empty (tip 24517544624004) empty empty) empty)
  (node (-567151482386800) empty empty empty (node (-33824531048710) empty (tip
  (-4433820031891)) empty empty empty) empty) empty empty)) empty) empty empty) empty (node 0
  (node 0 empty (node 0 empty empty empty (node 0 empty empty empty empty (tip 108935985131792))
  empty) empty (node 0 empty (node 0 (node 0 empty empty empty (node 0 empty empty empty empty
  (tip (-7057498576747))) empty) empty (node 0 empty empty empty empty (node 0 empty (tip
  (-16952250419003)) empty empty empty)) empty (node 0 empty empty empty (tip
  (-108935985131792)) empty)) (node 0 (node 0 empty (node 0 empty empty empty empty (tip
  33824531048710)) empty (node 0 empty empty empty empty (tip 27635945117382)) (node 0 empty
  (tip (-4433820031891)) empty empty empty)) (node (-3656665768054910) empty empty empty (node 0
  empty empty empty empty (tip 38987458048237)) (tip 542633937762796)) empty empty (node 0 empty
  empty empty (tip (-38987458048237)) empty)) empty (node 0 empty (node 0 empty empty empty (tip
  (-24517544624004)) empty) (node 91983734712789 empty (node 3551387511163 empty empty empty
  empty (tip (-3551387511163))) empty (tip (-33824514218452)) empty) empty empty)) empty) empty
  empty (node (-37146543245204648) (node 0 empty (node 0 empty empty (node 0 empty empty empty
  empty (node 0 empty (tip (-16952250419003)) empty empty empty)) (node 0 empty empty (tip
  294194695336564) empty empty) empty) (node 0 empty (node 0 empty empty empty (node 0 empty
  empty empty empty (tip 33824514218452)) (node 567151482386800 empty empty empty (tip
  24517544624004) empty)) empty (node 0 empty (node (-207980936298411) empty empty empty empty
  (tip 33824531048710)) empty empty (node 305938319238169 empty (tip (-4433820031891)) empty
  empty empty)) empty) empty (node 0 empty empty (node 0 empty (node 0 empty empty empty empty
  (tip (-3551387511163))) empty empty empty) empty empty)) (node (-1681235536359173) empty empty
  (node (-207980936298411) empty empty empty (node 0 empty empty empty empty (tip
  (-55271890234764))) (node (-602195461354735) empty empty empty (tip 7057498576747) empty))
  empty (node 0 empty empty empty (node 0 empty empty (tip (-38987458048237)) empty empty)
  empty)) empty empty (node 18573271622602324 empty (node 0 empty empty empty (node 0 empty
  empty (tip 260370181118112) empty empty) empty) (node 0 empty (tip (-2248387018745973)) empty
  (node 0 empty (tip (-241805467347121)) empty empty empty) empty) empty empty)) empty) empty
  empty) empty empty empty)

theorem r13_eq : Table.collect subtract rels13 = r13 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r14 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty empty empty (node 0 (node 0 empty
  empty empty (node 0 empty (node 0 empty empty empty empty (tip 38987497032848)) (node 0 empty
  empty empty empty (tip 55271896285697)) empty (node 0 empty (tip (-6791216574126)) (tip
  38987454854521) empty empty)) (node 1611340761430824 empty (node (-335546992269609) empty
  empty (tip 24517552790214) empty empty) (node 328175367168160 empty (tip (-4433802621369))
  empty (tip (-7057503805350)) empty) (node 0 empty (tip (-6791189538102)) empty empty empty)
  empty)) (node (-13702543981470896) (node 0 empty empty (node 68276376368595 empty empty empty
  empty (tip (-24717614741302))) (node 0 empty empty empty empty (tip (-7057503805350))) (tip
  340943038289826)) empty (node 0 empty empty empty empty (tip 328175367168160)) empty empty)
  (node 0 (node 0 empty empty empty (node 0 empty empty empty empty (tip 55271896285697)) empty)
  (node 0 empty empty empty (node 0 empty empty empty empty (tip 38987454854521)) empty) empty
  empty (node 0 empty empty empty (node (-38987497032848) empty (tip (-6791216574126)) empty
  empty empty) empty)) empty (node 0 (node 0 empty empty (node 0 empty empty empty (tip
  (-24717614741302)) empty) (node 0 empty (tip (-4433802621369)) empty empty empty) empty) (node
  0 empty empty empty (tip (-24517552790214)) empty) (node 0 empty (tip (-335546992269609))
  empty empty empty) empty empty)) empty) empty empty) empty (node 0 (node 0 empty empty empty
  (node 0 (node 0 empty (node 0 empty empty empty (node 0 empty empty empty empty (tip
  38987454854521)) empty) (node 0 empty empty empty (node 0 empty empty empty empty (tip
  55271896285697)) empty) empty (node 0 empty empty empty (node 0 empty (tip (-6791216574126))
  (tip 38987497032848) empty empty) empty)) (node (-5760832116170099) empty empty (node
  2044326996393508 empty empty empty (node 0 empty empty empty empty (tip (-7057503805350)))
  (tip 340943038289826)) empty empty) (node 0 empty empty empty (node 0 empty (node 0 empty
  empty empty empty (tip 38987497032848)) empty empty (node (-38987454854521) empty (tip
  (-6791216574126)) empty empty empty)) (node 2894506155693488 empty (tip (-360064545059823))
  empty (node 0 empty (tip (-6791189538102)) empty empty empty) empty)) empty (node 0 empty
  (node 0 empty empty empty (node 0 empty empty (tip 24517552790214) empty empty) empty) (node
  (-340943038289826) empty empty empty (node 0 empty (tip (-4433802621369)) empty empty empty)
  empty) empty empty)) empty) empty empty (node (-5760832116170099) (node 0 empty (node 0 empty
  empty (node 0 empty empty empty (node 68276376368595 empty empty empty empty (tip
  (-24717614741302))) (tip 365660653031128)) (node 0 empty empty empty empty (tip
  335232870973510)) empty) (node 0 empty empty empty empty (node 0 empty (node
  (-335546992269609) empty empty empty (tip 24517552790214) empty) empty (node 0 empty (tip
  (-4433802621369)) empty empty empty) empty)) empty empty) (node 0 empty empty empty (node 0
  empty empty (node 0 empty empty empty empty (tip (-55271896285697))) empty (node
  (-6791216574126) empty empty (tip (-38987454854521)) empty empty)) (node (-3558228515131257)
  empty empty (node (-332609169789529) empty empty empty (tip 7057503805350) empty) (tip
  (-3395594769051)) empty)) (node 0 empty (node 0 empty empty empty (node 0 empty empty empty
  empty (tip (-55271896285697))) empty) empty empty (node 0 empty empty empty (node 0 empty (tip
  (-38987497032848)) empty empty empty) empty)) empty (node 0 empty (node (-5760832116170099)
  empty empty (node 749496836275523 empty empty empty (tip 92993991109897) empty) empty empty)
  empty empty empty)) empty) empty empty) empty empty empty)

theorem r14_eq : Table.collect subtract rels14 = r14 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r15 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty empty empty (node 0 empty (node 0
  (node 0 empty empty empty empty (node 0 empty empty (tip (-20215162485074)) (tip
  (-23631633740970)) empty)) empty (node 0 (node 0 empty empty empty empty (tip
  (-24717621811387))) empty empty empty (node 20215125815038 empty empty empty (tip
  (-23631636926840)) empty)) (node 0 (node 0 empty empty empty empty (tip (-7057487430550)))
  empty (node 0 empty empty empty empty (tip (-7057480438007))) empty empty) (node
  2268309467166592 (node 0 empty empty (tip (-20215143730681)) (tip (-11815816697734)) empty)
  empty (node 117456869910117 empty empty empty (tip (-23631633740970)) empty) empty empty))
  (node 0 (node 0 empty (node (-207980944814152) empty empty empty empty (tip 33824537172674))
  empty empty (node 298880770984139 empty empty empty (tip (-7057480438007)) empty)) empty empty
  empty empty) empty (node (-2567186332045977) (node 0 empty (node 0 empty empty empty (tip
  (-20215102121373)) empty) empty empty empty) (node 0 empty empty (node 298876864879385 empty
  empty empty (tip (-20215162485074)) empty) empty empty) (node 0 empty (node 0 empty empty
  empty (tip (-20215125815038)) empty) empty empty empty) (node 0 empty empty (tip
  (-33824537172674)) empty empty) empty)) empty) empty empty) empty (node 0 (node 0 empty empty
  empty (node 0 (node 0 empty empty (node 0 empty (node (-207980944814152) empty empty empty
  empty (tip 33824537172674)) empty empty (node 298880770984139 empty empty empty (tip
  (-7057480438007)) empty)) empty (node 0 empty empty (node 0 empty empty empty (tip
  (-7057487430550)) empty) empty empty)) (node 0 (node 0 empty empty (node 0 empty empty empty
  empty (tip (-24717621811387))) empty (node 0 empty empty (tip (-20215125815038)) (tip
  (-11815818463420)) empty)) empty (node 0 empty empty empty empty (node 20215162485074 empty
  empty empty (tip (-23631633740970)) empty)) (node 0 empty empty (node 0 empty empty empty
  empty (tip (-7057487430550))) empty empty) (node 2469944564257233 empty empty (node
  319092008610066 empty empty empty (tip (-23631633395468)) empty) empty empty)) empty empty
  (node 0 empty (node (-298876864879385) empty empty (node 0 empty empty empty (tip
  (-20215143730681)) empty) empty empty) (node 2567186332045977 empty (node 0 empty empty empty
  (tip (-20215102121373)) empty) empty empty empty) empty empty)) empty) empty empty (node 0
  (node 0 empty (node 0 empty empty (node 0 empty empty empty empty (node 23631633740970 empty
  empty empty (tip (-20215162485074)) empty)) (node 0 empty empty (node 0 empty empty empty
  empty (tip (-24717621811387))) empty (node 23631636926840 empty empty (tip (-20215125815038))
  empty empty)) (node 0 empty empty (node 342723660759927 empty empty empty (tip
  (-20215143730681)) empty) (node 72252517635342 empty empty (tip (-20215102121373)) empty
  empty) empty)) (node 0 empty (node 0 empty empty empty empty (tip 24717621811387)) empty empty
  (node 0 empty (tip 20215125815038) empty empty empty)) (node 0 empty (node 0 empty empty empty
  empty (tip 7057487430550)) (node 0 empty (node (-207980944814152) empty empty empty empty (tip
  33824537172674)) empty empty (tip 305938251422146)) empty empty) (node 0 empty (node 0 empty
  empty (tip 20215143730681) empty empty) (node 0 empty (tip 20215102121373) empty empty empty)
  empty empty)) empty (node 0 empty (node (-207980944814152) empty empty empty empty (node
  (-597761541968278) empty empty empty (tip 7057480438007) empty)) empty empty (node 0 empty
  (node 0 empty empty empty (tip 7057487430550) empty) empty empty empty)) empty (node 0 empty
  (node (-2567186332045977) empty empty empty (node 0 empty empty (tip 24717621811387) empty
  empty) empty) empty (node 0 empty empty (node 0 empty (tip (-241805481986826)) empty empty
  empty) empty empty) empty)) empty) empty empty) empty empty empty)

theorem r15_eq : Table.collect subtract rels15 = r15 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r16 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty empty empty (node 0 empty empty (node
  0 (node 0 empty empty empty empty (node 0 empty (tip (-4433806842148)) empty empty empty))
  (node (-451836768334860) (node 0 empty empty empty empty (tip 33824515769318)) empty empty
  empty (tip 529866241780722)) empty (node 0 (node 0 empty empty empty empty (tip
  27635955281569)) (node 0 empty empty empty empty (tip 38987504288135)) empty empty (node
  (-38987504288135) empty (tip (-6791243847090)) empty empty empty)) (node (-554383810999712)
  (node 0 empty (tip (-4433790859849)) empty empty empty) (tip (-376511054462627)) empty empty
  empty)) empty (node 11664205095977900 (node 0 empty (node (-159550250132398) empty empty (tip
  60040009241388) empty empty) empty empty empty) (node (-3469685188644372) empty empty (tip
  (-60040009241388)) empty empty) empty (node 0 empty (node (-24517585121451) empty empty (tip
  24517569218990) empty empty) (node 0 empty (tip (-4433806842148)) empty empty empty) empty
  empty) empty)) empty) empty empty) empty (node 0 (node 0 empty empty empty (node 0 (node 0
  empty (node 0 empty empty (node 225918384167430 empty empty empty empty (tip 33824515769318))
  empty (node 554383810999712 empty empty (tip 24517569218990) empty empty)) (node 0 empty empty
  empty empty (node 0 empty (tip (-4433806842148)) empty empty empty)) (node 0 empty (node 0
  empty empty empty empty (tip 38987504288135)) (node 0 empty empty empty empty (tip
  55271910563138)) empty (node 0 empty (tip (-6791243847090)) (tip 38987504288135) empty empty))
  (node 0 empty (node (-175996734670588) empty empty (tip 24517585121451) empty empty) (node 0
  empty (tip (-4433790859849)) empty empty empty) empty empty)) empty empty empty (node
  5832102547988950 empty (node (-2969172992078506) empty empty (tip 500512196565866) empty
  empty) (node 0 empty (tip (-379140509506184)) empty empty empty) (node 0 empty (node
  (-24517569218990) empty empty (tip 24517585121451) empty empty) (node (-33824515769318) empty
  (tip (-4433790859849)) empty empty empty) empty empty) empty)) empty) empty empty (node 0
  (node 0 empty empty empty (node 0 empty (node 0 empty empty (node 225918384167430 empty empty
  empty empty (tip 33824515769318)) empty (node 554383810999712 empty empty (tip 24517569218990)
  empty empty)) (node 0 empty empty empty empty (node 0 empty (tip (-4433806842148)) empty empty
  empty)) empty (node 0 empty (node (-175996734670588) empty empty (tip 24517585121451) empty
  empty) (node 0 empty (tip (-4433790859849)) empty empty empty) empty empty)) (node 0 empty
  (node 0 empty empty (tip 250256098282933) (node 0 empty empty (tip 60040009241388) empty
  empty) empty) (node 0 empty (node (-159550250132398) empty empty empty (tip 60040009241388)
  empty) empty empty empty) empty empty)) empty (node 0 empty (node 0 empty empty empty empty
  (tip (-4433806842148))) empty (node 0 empty (node 0 empty empty empty empty (tip
  (-55271910563138))) empty empty (node (-3395621923545) empty (tip (-38987504288135)) empty
  empty empty)) (node (-175996734670588) empty (tip (-558817601859561)) empty empty empty))
  empty (node (-13148791592017153) empty (tip (-159550250132398)) empty (node 0 empty (node 0
  empty empty (tip 192093868398112) empty empty) empty empty empty) empty)) empty) empty empty)
  empty empty empty)

theorem r16_eq : Table.collect subtract rels16 = r16 := by
  apply Table.eq_of_sameTree
  decide +kernel

def r17 : Table :=
  (node 0 empty (node 0 (node 0 empty empty (node 0 empty empty empty (node 0 empty empty empty
  empty (node 0 empty (node 0 (node 0 empty empty (tip 30019999768039) empty empty) empty empty
  empty empty) (node 0 empty (tip (-60040029187614)) empty empty empty) empty empty)) empty)
  empty empty) empty (node 0 (node 0 empty empty empty (node 0 empty empty empty empty (node 0
  (node 0 empty (node 0 empty empty (tip 30020014593807) empty empty) empty empty empty) (node 0
  empty empty (tip (-60039999536078)) empty empty) empty empty empty)) empty) empty empty (node
  0 (node 0 empty empty empty empty (node 0 empty (node 0 empty empty (node 0 empty empty empty
  (tip 60039999536078) empty) empty empty) empty (node 0 empty (node 0 empty empty (tip
  60040029187614) empty empty) empty empty empty) empty)) empty empty empty empty) empty) empty
  empty) empty empty empty)

theorem r17_eq : Table.collect subtract rels17 = r17 := by
  apply Table.eq_of_sameTree
  decide +kernel

end MIPStar.LowerBd.Five.Data
